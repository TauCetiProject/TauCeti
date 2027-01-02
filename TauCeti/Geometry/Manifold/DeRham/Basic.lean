/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic

/-!
# The de Rham complex and its cohomology

The exterior derivative on smooth real-valued forms defines the nonnegative de Rham cochain
complex. Its cohomology is Mathlib's categorical homology, with a concrete linear class map from
closed forms, `HomologicalComplex.moduleCatHomologyClass` of their inclusion. This map is
surjective and its kernel consists exactly of exact forms; exact forms in degree zero are zero,
and exact one-forms are differentials of smooth real functions.
On a manifold modelled on a finite-dimensional space every alternating form of degree above the
dimension is zero, so de Rham cohomology vanishes there, and every top form on an oriented
manifold is closed (`TauCeti.mem_closedForms_top`).
De Rham cohomology also vanishes on the empty manifold, in every degree.

The construction applies to manifolds of class `C²` with corners and does not require finite
dimensionality, separation, or completeness of the model space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17.
* Mathlib's `CochainComplex.of` provides the complex.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

variable (M) in
/-- The nonnegative cochain complex of smooth real-valued differential forms. -/
def deRhamComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (SmoothForm I M ℝ k))
    (fun k ↦ ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k))
    (fun k ↦ ModuleCat.hom_ext (mextDerivₗ_comp_mextDerivₗ I (F := ℝ) k))

/-- The canonical identification of the degree-`k` object with smooth `k`-forms.
This isomorphism makes the form carrier available without unfolding the complex. -/
def deRhamComplexXIso (k : ℕ) :
    (deRhamComplex I M).X k ≅ ModuleCat.of ℝ (SmoothForm I M ℝ k) :=
  by
    unfold deRhamComplex
    exact Iso.refl _

/-- Under the canonical identifications of the objects, the differential is the exterior
 derivative. -/
@[reassoc]
theorem deRhamComplex_d (k : ℕ) :
    (deRhamComplex I M).d k (k + 1) ≫ (deRhamComplexXIso I (M := M) (k + 1)).hom =
      (deRhamComplexXIso I (M := M) k).hom ≫ ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k) := by
  dsimp +instances [deRhamComplexXIso, deRhamComplex]
  simp

/-- The differential of the de Rham complex, evaluated on an element. -/
theorem deRhamComplex_d_apply (k : ℕ) (x : (deRhamComplex I M).X k) :
    (deRhamComplex I M).d k (k + 1) x =
      (deRhamComplexXIso I (k + 1)).inv
        (mextDerivₗ I (F := ℝ) k ((deRhamComplexXIso I k).hom x)) := by
  rw [(Iso.eq_comp_inv _).mpr (deRhamComplex_d I (M := M) k), ModuleCat.comp_apply,
    ModuleCat.comp_apply, ConcreteCategory.hom_ofHom]

variable (M) in
/-- The submodule of smooth forms whose exterior derivative vanishes. -/
def closedForms (k : ℕ) : Submodule ℝ (SmoothForm I M ℝ k) :=
  LinearMap.ker (mextDerivₗ I (F := ℝ) k)

/-- A smooth form is closed precisely when its exterior derivative vanishes. -/
@[simp]
theorem mem_closedForms {k : ℕ} (φ : SmoothForm I M ℝ k) :
    φ ∈ closedForms I M k ↔ mextDeriv φ.val = 0 := by
  simp only [closedForms, LinearMap.mem_ker, ← Subtype.val_inj, mextDerivₗ_apply,
    Submodule.coe_zero]

variable {I} in
/-- A smooth form lies in the submodule of closed forms precisely when it is closed. -/
theorem SmoothForm.mem_closedForms_iff_isClosed {k : ℕ} {φ : SmoothForm I M ℝ k} :
    φ ∈ closedForms I M k ↔ φ.IsClosed :=
  (TauCeti.mem_closedForms I φ).trans (SmoothForm.isClosed_def φ).symm

variable {I} in
/-- A closed smooth form lies in the submodule of closed forms. -/
theorem SmoothForm.IsClosed.mem_closedForms {k : ℕ} {φ : SmoothForm I M ℝ k} (hφ : φ.IsClosed) :
    φ ∈ closedForms I M k :=
  SmoothForm.mem_closedForms_iff_isClosed.2 hφ

/-- A smooth form is closed precisely when its exterior derivative, as a smooth form, vanishes. -/
theorem mem_closedForms_iff_mextDerivₗ_eq_zero {k : ℕ} (φ : SmoothForm I M ℝ k) :
    φ ∈ closedForms I M k ↔ mextDerivₗ I (F := ℝ) k φ = 0 :=
  LinearMap.mem_ker

variable {I} in
/-- Transporting a smooth form along an equality of degrees does not change whether it is
closed. -/
theorem cast_mem_closedForms_iff {a b : ℕ} (h : a = b) {φ : SmoothForm I M ℝ a} :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ ∈ closedForms I M b ↔
      φ ∈ closedForms I M a := by
  subst h
  rfl

variable (M) in
/-- Exact forms are exterior derivatives of smooth forms in positive degree, and zero in
 degree zero. -/
def exactForms : (k : ℕ) → Submodule ℝ (SmoothForm I M ℝ k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (mextDerivₗ I (F := ℝ) k)

/-- There are no nonzero exact forms in degree zero. -/
@[simp]
theorem exactForms_zero : exactForms I M 0 = ⊥ := (rfl)

/-- In positive degree, exact forms are the range of the exterior derivative. -/
@[simp]
theorem exactForms_succ (k : ℕ) :
    exactForms I M (k + 1) = LinearMap.range (mextDerivₗ I (F := ℝ) k) := (rfl)

/-- An exact smooth real one-form is the differential of a smooth real function.
This identifies its smooth zero-form primitive with a function and requires no finite
dimensionality, separation, connectedness, or completeness assumptions. -/
theorem exists_contMDiff_mextDeriv_eq_of_mem_exactForms {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ exactForms I M 1) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      mextDeriv (RoughForm.ofFunction I f) = (φ : RoughForm I M ℝ 1) := by
  rw [exactForms_succ, LinearMap.mem_range] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  have hs := ψ.isSmoothForm
  rw [RoughForm.eq_ofFunction (ψ : RoughForm I M ℝ 0), isSmoothForm_ofFunction_iff] at hs
  refine ⟨fun x ↦ (ψ : RoughForm I M ℝ 0) x 0, hs, ?_⟩
  rw [← RoughForm.eq_ofFunction]
  simpa only [mextDerivₗ_apply] using congrArg Subtype.val hψ

/-- An exact smooth form is closed. -/
theorem exactForms_le_closedForms (k : ℕ) : exactForms I M k ≤ closedForms I M k := by
  cases k with
  | zero => simp
  | succ k =>
    exact LinearMap.range_le_ker_iff.mpr (mextDerivₗ_comp_mextDerivₗ I (F := ℝ) k)

/-- The exterior derivative of a smooth form is closed. -/
theorem mextDerivₗ_mem_closedForms (k : ℕ) (φ : SmoothForm I M ℝ k) :
    mextDerivₗ I (F := ℝ) k φ ∈ closedForms I M (k + 1) :=
  exactForms_le_closedForms I (k + 1) (LinearMap.mem_range_self _ φ)

/-- On a manifold of finite dimension at most `k`, every smooth `k`-form is closed. -/
theorem mem_closedForms_of_finrank_le [FiniteDimensional ℝ E] {k : ℕ}
    (h : Module.finrank ℝ E ≤ k) (φ : SmoothForm I M ℝ k) : φ ∈ closedForms I M k :=
  (mem_closedForms I φ).mpr (mextDeriv_eq_zero_of_finrank_le h _)

variable {I} in
/-- **Every top form is closed**: on a manifold with an orientation of dimension `m`, every smooth
form of degree `k ≥ m` is closed. -/
theorem mem_closedForms_top [FiniteDimensional ℝ E] {m k : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hk : m ≤ k) (φ : SmoothForm I M ℝ k) :
    φ ∈ closedForms I M k :=
  mem_closedForms_of_finrank_le I (o.card_eq.symm.trans_le (by rwa [Fintype.card_fin])) φ

variable (M) in
/-- De Rham cohomology is the categorical homology of the de Rham complex. -/
abbrev deRhamCohomology (k : ℕ) : Type _ :=
  (deRhamComplex I M).homology k

/-- A closed form, viewed in the de Rham complex, is killed by the differential. -/
theorem deRhamComplex_d_eq_zero_of_mem_closedForms (k : ℕ) {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ closedForms I M k) :
    (deRhamComplex I M).d k (k + 1) ((deRhamComplexXIso I k).inv φ) = 0 := by
  rw [deRhamComplex_d_apply]
  simp [(mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ]

namespace deRhamCohomology

/-- The cohomology class of a closed smooth form, the homology class of the corresponding cycle
of the de Rham complex. -/
def mk (k : ℕ) : closedForms I M k →ₗ[ℝ] deRhamCohomology I M k :=
  (deRhamComplex I M).moduleCatHomologyClass (Z := closedForms I M k) (CochainComplex.next ℕ k)
    ((deRhamComplexXIso I k).inv.hom ∘ₗ (closedForms I M k).subtype) fun φ ↦ by
      rw [LinearMap.comp_apply]
      exact deRhamComplex_d_eq_zero_of_mem_closedForms I k φ.property

/-- The class map is the homology class map of the inclusion of closed forms into the de Rham
complex. -/
theorem mk_eq_moduleCatHomologyClass (k : ℕ) :
    mk I (M := M) k =
      (deRhamComplex I M).moduleCatHomologyClass (Z := closedForms I M k)
        (CochainComplex.next ℕ k) ((deRhamComplexXIso I k).inv.hom ∘ₗ (closedForms I M k).subtype)
        fun φ ↦ by
          rw [LinearMap.comp_apply]
          exact deRhamComplex_d_eq_zero_of_mem_closedForms I k φ.property :=
  (rfl)

variable {I} in
/-- The transport along an equality of degrees of the class of a closed form is the class of the
transported form. This compares classes in degrees such as `2 * (k + l)` and `2 * k + 2 * l`, which
are equal but not by definition. -/
theorem cast_mk {a b : ℕ} (h : a = b) (φ : closedForms I M a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ deRhamCohomology I M q) h (mk I a φ) =
      mk I b ⟨_, (cast_mem_closedForms_iff h).2 φ.property⟩ := by
  subst h
  rfl

/-- Every de Rham cohomology class is represented by a closed smooth form. -/
theorem mk_surjective (k : ℕ) : Function.Surjective (mk I (M := M) k) := by
  rw [mk]
  refine (deRhamComplex I M).moduleCatHomologyClass_surjective _ _ _ fun x hx ↦ ?_
  rw [deRhamComplex_d_apply] at hx
  refine ⟨⟨(deRhamComplexXIso I k).hom x, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr
    ((LinearEquiv.map_eq_zero_iff (deRhamComplexXIso I (M := M) (k + 1)).toLinearEquiv.symm).mp
      hx)⟩, ?_⟩
  simp

/-- A closed form represents zero precisely when it is exact. -/
@[simp]
theorem mk_eq_zero_iff (k : ℕ) (φ : closedForms I M k) :
    mk I k φ = 0 ↔ φ.val ∈ exactForms I M k := by
  cases k with
  | zero =>
    rw [mk, (deRhamComplex I M).moduleCatHomologyClass_eq_zero_iff _ _ _
        CochainComplex.prev_nat_zero, exactForms_zero, Submodule.mem_bot,
      (deRhamComplex I M).shape 0 0 (by simp)]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, exists_const, LinearMap.comp_apply,
      Submodule.subtype_apply]
    exact ⟨fun h ↦ by simpa using congrArg (deRhamComplexXIso I (M := M) 0).hom.hom h.symm,
      fun h ↦ by simp [h]⟩
  | succ k =>
    rw [mk, (deRhamComplex I M).moduleCatHomologyClass_eq_zero_iff _ _ _
        (CochainComplex.prev_nat_succ k), exactForms_succ, LinearMap.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨(deRhamComplexXIso I k).hom y, ?_⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨(deRhamComplexXIso I k).inv ψ, ?_⟩⟩
    · rw [deRhamComplex_d_apply] at hy
      simpa using congrArg (deRhamComplexXIso I (M := M) (k + 1)).hom.hom hy
    · rw [deRhamComplex_d_apply]
      simp [hψ]

/-- The kernel of the cycle-class map is exactly the submodule of exact forms inside closed
 forms. -/
theorem ker_mk (k : ℕ) :
    LinearMap.ker (mk I (M := M) k) =
      (exactForms I M k).comap (closedForms I M k).subtype := by
  ext φ
  exact mk_eq_zero_iff I k φ

/-- Two closed forms have the same class precisely when they differ by an exact form. -/
theorem mk_eq_mk_iff (k : ℕ) (φ ψ : closedForms I M k) :
    mk I k φ = mk I k ψ ↔ φ.val - ψ.val ∈ exactForms I M k := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- Adding an exact form `dγ` to a closed form does not change its de Rham class. -/
theorem mk_eq_mk_of_eq_add_mextDerivₗ {k : ℕ} {φ ψ : closedForms I M (k + 1)}
    (γ : SmoothForm I M ℝ k) (h : ψ.val = φ.val + mextDerivₗ I k γ) :
    mk I (k + 1) ψ = mk I (k + 1) φ := by
  rw [mk_eq_mk_iff, h, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ γ

end deRhamCohomology

variable (M) in
/-- De Rham cohomology of the empty manifold vanishes in every degree. -/
theorem _root_.ModelWithCorners.subsingleton_deRhamCohomology_of_isEmpty [IsEmpty M] (k : ℕ) :
    Subsingleton (deRhamCohomology I M k) :=
  (deRhamCohomology.mk_surjective I k).subsingleton

variable (M) in
/-- De Rham cohomology vanishes in degrees above the dimension of the model, where every
alternating form is zero. -/
theorem subsingleton_deRhamCohomology_of_finrank_lt [FiniteDimensional ℝ E] {k : ℕ}
    (hk : Module.finrank ℝ E < k) : Subsingleton (deRhamCohomology I M k) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  -- Each tangent space `TangentSpace I x` is the model space `E`.
  have hφ : φ = 0 := Subtype.ext <| Subtype.ext <| funext fun x ↦
    ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by rw [Fintype.card_fin]; exact hk)
  rw [hφ, map_zero]

end TauCeti
