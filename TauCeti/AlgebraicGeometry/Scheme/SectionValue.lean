/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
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
  of the pull-back of `s` along `g`; `sectionValue_appLE` is the same for the pull-back
  `g.appLE V U h s` to an open `U` through which `x` factors.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_comp_ι`: at a point `w` of the open subscheme `U`,
  the value of a regular function on `U` is the pull-back along `w` of the corresponding global
  function of `U`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_specMap`: on `Spec A`, the value at the point of a
  ring homomorphism `φ : A ⟶ R` of the function of `a : A` is `φ a`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_homEquivAlgHom_symm`: the same for the point of an
  algebra homomorphism `ψ : A →ₐ[k] B`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_app_ΓSpecIso_inv`: for a morphism `g : X ⟶ Spec A`,
  the value at `x` of the pull-back along `g` of the function of `c : A` is the image of `c` under
  the ring homomorphism of `x ≫ g`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_baseRingToGlobalSections`: on a scheme over `Spec k`,
  the function of a constant `c : k` takes the value `c` at every section of the structure morphism.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_specMap_comp`: for a ring homomorphism `φ : R ⟶ S`,
  the value at the image point `Spec.map φ ≫ x` is the image under `φ` of the value at `x`, when
  `x` factors through the open.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_of_apply_closedPoint_mem`: for a local ring `R` and a
  point mapping the closed point into `U`, the value is the image of the germ.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_fromSpecStalk`: the value at the canonical point
  `Spec 𝒪_{X, x} ⟶ X` is the germ at `x`.
* `AlgebraicGeometry.Scheme.Hom.apply_closedPoint_mem_basicOpen_iff`: for a local ring `R`, the
  point `x` maps the closed point into the basic open of `s` exactly when it maps it into the
  domain of `s` and the value of `s` is a unit.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_eq_descResidueField_evaluation`: at a point with
  values in a field `K`, the value is the image in `K` of Mathlib's value in the residue field.
* `AlgebraicGeometry.Scheme.eq_of_sectionValue_eq_of_denseRange`: on a reduced scheme, a regular
  function is determined by its values at a dense family of field-valued points.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_specMap_comp_fromSpec` and
  `AlgebraicGeometry.Scheme.Hom.ext_of_sectionValue_eq`: the point of an affine open `U` given by
  a ring homomorphism `ρ : Γ(X, U) ⟶ R` has the values `ρ s`, and a point that factors through an
  affine open is determined by the values of the regular functions on it.
* `AlgebraicGeometry.Scheme.Hom.preimage_basicOpen_eq_top_of_isUnit_sectionValue`: a point at
  which the value of a regular function `s` is a unit factors through the basic open of `s`.
* `AlgebraicGeometry.Scheme.Hom.isUnit_appLE_of_le_preimage_basicOpen`: conversely, a regular
  function `a` pulls back to a unit on every open that a morphism maps into the basic open of `a`.
* `AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_eq_of_mem_basicOpen`: a point with values
  in a local ring whose closed point lies in a basic open `D(f)` of an affine open `W` factors
  through `Spec Γ(X, W)[1/f]`.
* `AlgebraicGeometry.IsAffineOpen.exists_sectionValue_mul_pow_eq`: near a point of an affine open
  `U`, the values of a regular function are quotients `b / a ^ n` of values of regular functions
  on `U`.
* `AlgebraicGeometry.IsAffineOpen.exists_algebra_residueField_primeIdealOf`: on an affine open `V`
  around `s`, the pull-back of regular functions along `Spec κ(s) ⟶ X` factors through the residue
  field of the prime of `Γ(X, V)` corresponding to `s`.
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

/-- At a point that factors through `U`, the value of the pull-back `g.appLE V U h s` of a regular
function `s` on `V` is the value of `s` at the image point `x ≫ g`. -/
theorem sectionValue_appLE (g : X ⟶ Y) {V : Y.Opens} (h : U ≤ g ⁻¹ᵁ V) (hx : x ⁻¹ᵁ U = ⊤)
    (s : Γ(Y, V)) : x.sectionValue (g.appLE V U h s) = (x ≫ g).sectionValue s := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, sectionValue_res x _ hx, sectionValue_comp]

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

/-- On `Spec A` over a ring `k`, the value at the point of a `k`-algebra homomorphism
`ψ : A →ₐ[k] B` of a global function is the image under `ψ` of the corresponding element of `A`. -/
theorem sectionValue_homEquivAlgHom_symm {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ψ : A →ₐ[k] B) (s : Γ(Spec (.of A), ⊤)) :
    (Spec.homEquivAlgHom.symm ψ).val.sectionValue s = ψ ((ΓSpecIso (.of A)).hom s) :=
  -- The underlying morphism of `Spec.homEquivAlgHom.symm ψ` is `Spec.map ψ` by definition.
  sectionValue_specMap (CommRingCat.ofHom ψ.toRingHom) s

/-- For a morphism `g : X ⟶ Spec A`, the value at `x` of the pull-back along `g` of the function of
`c : A` is the image of `c` under the ring homomorphism `A ⟶ R` of `x ≫ g`. -/
theorem sectionValue_app_ΓSpecIso_inv {A : CommRingCat.{u}} (g : X ⟶ Spec A) (c : A) :
    x.sectionValue (g.app ⊤ ((ΓSpecIso A).inv c)) = (Spec.preimage (x ≫ g)).hom c := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (x ≫ g)
  rw [← sectionValue_comp, ← hφ, sectionValue_specMap, Iso.inv_hom_id_apply, Spec.preimage_map]

/-- On a scheme over `Spec k`, the function of a constant `c : k` takes the value `c` at every
`k`-valued point over `Spec k`. -/
theorem sectionValue_baseRingToGlobalSections {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    {x : Spec (.of k) ⟶ X} (hx : x ≫ X ↘ Spec (.of k) = 𝟙 _) (c : k) :
    x.sectionValue (Scheme.Modules.baseRingToGlobalSections k X c) = c := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply]
  refine (sectionValue_app_ΓSpecIso_inv x (X ↘ Spec (.of k)) c).trans ?_
  rw [hx, Spec.preimage_id]
  simp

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

/-- The value of a regular function on `U` at the canonical point `Spec 𝒪_{X, p} ⟶ X` of a point
`p` of `U` is its germ at `p`. -/
theorem sectionValue_fromSpecStalk {p : X} (hp : p ∈ U) (s : Γ(X, U)) :
    (X.fromSpecStalk p).sectionValue s = X.presheaf.germ U p hp s := by
  rw [sectionValue_of_apply_closedPoint_mem _ (by simpa using hp), stalkClosedPointTo_fromSpecStalk]
  exact X.presheaf.germ_stalkSpecializes_apply _
    (specializes_of_eq X.fromSpecStalk_closedPoint.symm) s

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

/-- A point at which the value of a regular function `s` is a unit factors through the basic open
of `s`. -/
theorem preimage_basicOpen_eq_top_of_isUnit_sectionValue {s : Γ(X, U)}
    (h : IsUnit (x.sectionValue s)) : x ⁻¹ᵁ X.basicOpen s = ⊤ := by
  by_cases hU : x ⁻¹ᵁ U = ⊤
  · -- The pull-back of `s` to `Spec R` is a unit, so its basic open is everything.
    rw [sectionValue_of_preimage_eq_top x hU] at h
    have h' : IsUnit (x.appLE U ⊤ hU.ge s) :=
      (MulEquiv.isUnit_map (ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv).mp h
    simpa only [Scheme.basicOpen_appLE, top_inf_eq] using Scheme.basicOpen_of_isUnit _ h'
  · -- The value is `0` by convention, so `R` is the zero ring and `Spec R` is empty.
    rw [sectionValue_of_preimage_ne_top x hU] at h
    have := (subsingleton_or_nontrivial R).resolve_right fun _ ↦ not_isUnit_zero h
    have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact SetLike.ext fun p ↦ isEmptyElim p

/-- A regular function `a` on `V` pulls back along `g : T ⟶ X` to a unit on every open `W` that `g`
maps into the basic open of `a`. -/
theorem isUnit_appLE_of_le_preimage_basicOpen {T : Scheme.{u}} (g : T ⟶ X) {V : X.Opens}
    (a : Γ(X, V)) {W : T.Opens} (hWV : W ≤ g ⁻¹ᵁ V) (hW : W ≤ g ⁻¹ᵁ X.basicOpen a) :
    IsUnit (g.appLE V W hWV a) := by
  rw [← g.map_appLE hW (homOfLE (X.basicOpen_le a)).op, CommRingCat.comp_apply]
  exact (RingedSpace.isUnit_res_basicOpen _ a).map (g.appLE (X.basicOpen a) W hW).hom

/-! ### Points of an affine open -/

section IsAffineOpen

/-- At the point of an affine open `U` given by a ring homomorphism `ρ : Γ(X, U) ⟶ R`, the value
of a regular function `s` on `U` is `ρ s`. -/
theorem sectionValue_specMap_comp_fromSpec (hU : IsAffineOpen U) (ρ : Γ(X, U) ⟶ R)
    (s : Γ(X, U)) : (Spec.map ρ ≫ hU.fromSpec).sectionValue s = ρ s := by
  rw [sectionValue_comp, hU.fromSpec_app_self, CommRingCat.comp_apply,
    sectionValue_res _ (eqToHom hU.fromSpec_preimage_self) (by simp), sectionValue_specMap]
  simp

/-- The value of a regular function `s` on an affine open `U` at the canonical point
`Spec Γ(X, U) ⟶ X` of `U` is `s`. -/
@[simp]
theorem sectionValue_fromSpec (hU : IsAffineOpen U) (s : Γ(X, U)) :
    hU.fromSpec.sectionValue s = s := by
  simpa using sectionValue_specMap_comp_fromSpec hU (𝟙 _) s

/-- A point that factors through an affine open `U` is the point of `U` given by its values on the
regular functions on `U`. -/
theorem eq_specMap_comp_fromSpec (hU : IsAffineOpen U) (h : x ⁻¹ᵁ U = ⊤) :
    x = Spec.map (x.appLE U ⊤ h.ge ≫ (ΓSpecIso R).hom) ≫ hU.fromSpec := by
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec x (isAffineOpen_top _) h.ge,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc]
  simp

/-- A point `y` of `X` with values in a local ring whose closed point lies in the basic open of a
function `f` on an affine open `W` factors through `Spec Γ(X, W)[1/f]`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_eq_of_mem_basicOpen
    {W : X.Opens} (hW : IsAffineOpen W) (f : Γ(X, W)) {T : CommRingCat.{u}} [IsLocalRing T]
    (y : Spec T ⟶ X) (hy : y (closedPoint T) ∈ X.basicOpen f) :
    ∃ θ : CommRingCat.of (Localization.Away f) ⟶ T,
      Spec.map θ ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) (Localization.Away f))) ≫
        hW.fromSpec = y := by
  let c := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) (Localization.Away f))) ≫ hW.fromSpec
  have hc : c.opensRange = X.basicOpen f := by
    rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_localizationAway,
      hW.fromSpec_image_basicOpen]
  have h_range : Set.range y ⊆ Set.range c := by
    have h_top := Scheme.preimage_eq_top_of_closedPoint_mem y hy
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ y ⁻¹ᵁ X.basicOpen f := by
      rw [h_top]
      trivial
    exact (SetLike.ext_iff.mp hc _).mpr hp
  obtain ⟨θ, hθ⟩ := Scheme.Hom.exists_specMap_comp_eq_of_range_subset c y h_range
  exact ⟨CommRingCat.ofHom θ, hθ⟩

/-- Two points at which every regular function on an affine open `U` has the same value are equal,
if one of them factors through `U`. -/
theorem ext_of_sectionValue_eq (hU : IsAffineOpen U) {x y : Spec R ⟶ X} (hy : y ⁻¹ᵁ U = ⊤)
    (h : ∀ s : Γ(X, U), x.sectionValue s = y.sectionValue s) : x = y := by
  -- The value of `1` at `x` is `1`, a unit, so `x` factors through `D (1) = U` too.
  have hx : x ⁻¹ᵁ U = ⊤ := by
    have h1 := preimage_basicOpen_eq_top_of_isUnit_sectionValue x (s := (1 : Γ(X, U)))
      (by rw [h 1, sectionValue_one y hy]; exact isUnit_one)
    rwa [Scheme.basicOpen_one] at h1
  rw [eq_specMap_comp_fromSpec x hU hx, eq_specMap_comp_fromSpec y hU hy]
  congr 2
  ext s
  simpa only [sectionValue_of_preimage_eq_top _ hx, sectionValue_of_preimage_eq_top _ hy] using h s

/-- Near a point `p` of an affine open `U`, a regular function `s` on an open `V` containing `p`
is a quotient `b / a ^ n` of regular functions on `U` with `p` in the basic open `D (a)`: the
values satisfy `s * a ^ n = b` at every point that factors through `D (a)`. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_sectionValue_mul_pow_eq {V : X.Opens}
    (hU : IsAffineOpen U) {p : X} (hpU : p ∈ U) (hpV : p ∈ V) (s : Γ(X, V)) :
    ∃ (a b : Γ(X, U)) (n : ℕ), p ∈ X.basicOpen a ∧
      ∀ {R : CommRingCat.{u}} (y : Spec R ⟶ X), y ⁻¹ᵁ X.basicOpen a = ⊤ →
        y.sectionValue s * y.sectionValue a ^ n = y.sectionValue b := by
  obtain ⟨a, haV, hpa⟩ := hU.exists_basicOpen_le ⟨_, hpV⟩ hpU
  have := hU.isLocalization_basicOpen a
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a (X.presheaf.map (homOfLE haV).op s)
  -- The `algebraMap` of the localisation `Γ(X, D (a))` of `Γ(X, U)` is the restriction map.
  have hb' : X.presheaf.map (homOfLE haV).op s *
      X.presheaf.map (homOfLE (X.basicOpen_le a)).op a ^ n =
        X.presheaf.map (homOfLE (X.basicOpen_le a)).op b := hb
  refine ⟨a, b, n, hpa, fun y hy ↦ ?_⟩
  simpa only [sectionValue_mul, sectionValue_pow _ hy, sectionValue_res _ _ hy]
    using congrArg y.sectionValue hb'

/-- For an affine open `V` containing `s`, the pull-back of regular functions on `V` along
`Spec κ(s) ⟶ X` factors through the residue field of the prime of `Γ(X, V)` corresponding to `s`:
`Γ(Spec κ(s), ⊤)` is an algebra over this residue field, compatibly with the pull-back. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_algebra_residueField_primeIdealOf
    {V : X.Opens} (hV : IsAffineOpen V) {s : X} (hs : s ∈ V)
    (hle : ⊤ ≤ X.fromSpecResidueField s ⁻¹ᵁ V) :
    letI := ((X.fromSpecResidueField s).appLE V ⊤ hle).hom.toAlgebra
    ∃ _ : Algebra (hV.primeIdealOf ⟨s, hs⟩).asIdeal.ResidueField Γ(Spec (X.residueField s), ⊤),
      IsScalarTower Γ(X, V) (hV.primeIdealOf ⟨s, hs⟩).asIdeal.ResidueField
        Γ(Spec (X.residueField s), ⊤) := by
  let p := hV.primeIdealOf ⟨s, hs⟩
  let g := X.fromSpecResidueField s
  let φ := g.appLE V ⊤ hle
  -- The prime `p` is killed by the pull-back and its complement is inverted.
  have h₀ : p.asIdeal ≤ RingHom.ker φ.hom := fun a ha ↦ by
    have hs' : s ∉ X.basicOpen a := fun h ↦
      (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨s, hs⟩ a).mp h ha
    refine (basicOpen_eq_bot_iff (φ a)).mp ?_
    rw [Scheme.basicOpen_appLE, top_inf_eq, eq_bot_iff]
    intro z hz
    rw [Scheme.Hom.mem_preimage, Scheme.fromSpecResidueField_apply] at hz
    exact (hs' hz).elim
  have h₁ : p.asIdeal.primeCompl ≤ (IsUnit.submonoid _).comap φ.hom := fun a ha ↦
    isUnit_appLE_of_le_preimage_basicOpen g a hle (Scheme.fromSpecResidueField_preimage_eq_top s
      ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨s, hs⟩ a).mpr ha)).ge
  let := φ.hom.toAlgebra
  let := (Ideal.ResidueField.lift p.asIdeal φ.hom h₀ h₁).toAlgebra
  exact ⟨this, .of_algebraMap_eq fun r ↦ (Ideal.ResidueField.lift_algebraMap _ _ h₀ h₁ r).symm⟩

end IsAffineOpen

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

/-- On a reduced scheme, two regular functions on an open subset with the same values at a family
of points with values in fields `K i` are equal, if the images of these points are dense. The
fields may vary with the point, as for the closed points of `Spec ℤ`. -/
theorem eq_of_sectionValue_eq_of_denseRange {X : Scheme.{u}} [IsReduced X] {U : X.Opens}
    {ι : Type*} {K : ι → Type u} [∀ i, Field (K i)] {x : ∀ i, Spec (.of (K i)) ⟶ X}
    (hx : DenseRange fun i ↦ x i default) {s t : Γ(X, U)}
    (hst : ∀ i, (x i).sectionValue s = (x i).sectionValue t) : s = t := by
  have hx' : DenseRange fun i ↦ x i (closedPoint (K i)) :=
    (funext fun i ↦ congrArg (x i) (Subsingleton.elim _ _) :
      (fun i ↦ x i default) = fun i ↦ x i (closedPoint (K i))) ▸ hx
  refine sub_eq_zero.1 (X.eq_zero_of_evaluation_eq_zero_on_dense (s - t) hx' ?_)
  rintro _ ⟨i, rfl⟩ hU
  refine (map_eq_zero_iff _ (X.descResidueField (stalkClosedPointTo (x i))).hom.injective).1 ?_
  exact (Hom.sectionValue_eq_descResidueField_evaluation (x i) hU (s - t)).symm.trans
    (by rw [Hom.sectionValue_sub, hst, sub_self])

end AlgebraicGeometry.Scheme
