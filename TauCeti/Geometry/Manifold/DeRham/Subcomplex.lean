/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.LinearAlgebra.LinearMap.Ker
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Subcomplexes of the de Rham complex

Many cohomology theories on a manifold `M` are computed by a family of smooth forms that is
stable under the exterior derivative: the forms invariant under a group, the basic forms of a Lie
group action, which vanish moreover on the orbit directions and model the forms on the orbit
space, or the invariant forms on the objects of a groupoid. This file treats them uniformly.

A *de Rham subcomplex* `S` of `M` (`TauCeti.DeRhamSubcomplex`) consists of a subspace
`S.forms k` of the smooth real `k`-forms for every `k`, with `d (S.forms k) ⊆ S.forms (k + 1)`. Its
cohomology `S.cohomology k` is the homology of the resulting cochain complex: the closed forms of
`S` modulo the exterior derivatives of forms of `S`
(`TauCeti.DeRhamSubcomplex.cohomology.mk_eq_mk_iff`).
In general a form of `S` that is exact on `M` has no primitive in `S`, so `S.cohomology k` is not
a subspace of the de Rham cohomology of `M`.
The full de Rham complex is the subcomplex `⊤`, whose cohomology is the de Rham cohomology of `M`
(`TauCeti.DeRhamSubcomplex.topCohomologyEquiv`).

A smooth map `f : N → M` pulling the forms of a subcomplex `T` of `M` back to forms of a
subcomplex `S` of `N` induces a map `T.cohomology k → S.cohomology k`
(`TauCeti.DeRhamSubcomplex.map`), functorially. If `f^*` is a bijection from the forms of `T` onto
those of `S`, it induces an isomorphism (`TauCeti.DeRhamSubcomplex.equivOfBijOn`). Two maps joined
by a smooth homotopy `F : N × [0, 1] → M` induce the same map as soon as the homotopy operator
`φ ↦ h (F^* φ)` carries the forms of `T` to forms of `S`
(`TauCeti.DeRhamSubcomplex.map_eq_of_homotopy`).

## Main definitions

* `TauCeti.DeRhamSubcomplex`: a family of subspaces of smooth forms stable under `d`.
* `TauCeti.DeRhamSubcomplex.ι`: the inclusion of its complex into the de Rham complex.
* `TauCeti.DeRhamSubcomplex.cohomology`: its cohomology, with the class map
  `TauCeti.DeRhamSubcomplex.cohomology.mk` from closed forms.
* `TauCeti.DeRhamSubcomplex.map`: functoriality under smooth maps compatible with the subcomplexes.
* `TauCeti.DeRhamSubcomplex.topCohomologyEquiv`: the cohomology of the full subcomplex `⊤` is de
  Rham cohomology.
* `TauCeti.DeRhamSubcomplex.equivOfBijOn`: the isomorphism induced by a map whose pullback is a
  bijection between the forms of the two subcomplexes.

## Main results

* `TauCeti.DeRhamSubcomplex.cohomology.mk_eq_mk_iff`: two closed forms of `S` have the same
  class exactly when they differ by the exterior derivative of a form of `S`.
* `TauCeti.DeRhamSubcomplex.exists_mem_closedForms_mpullback_eq`: when pullback is onto the forms
  in one degree and injective in the next, closed forms descend.
* `TauCeti.DeRhamSubcomplex.exists_mem_closedForms_mpullback_eq_of_bijOn`: if pullback is a
  bijection between the forms of two subcomplexes, every closed form is the pullback of a closed
  form.
* `TauCeti.DeRhamSubcomplex.map_eq_of_homotopy`: homotopy invariance.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §1 and §4.
* W. Greub, S. Halperin and R. Vanstone, *Connections, Curvature, and Cohomology*, Volume II,
  Academic Press, 1973 (cohomology of invariant and of horizontal invariant forms).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

section Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A **subcomplex of the de Rham complex** of `M`: a subspace of the smooth real `k`-forms for
every degree `k`, stable under the exterior derivative. -/
@[ext]
structure DeRhamSubcomplex where
  /-- The forms of degree `k` that belong to the subcomplex. -/
  forms (k : ℕ) : Submodule ℝ (SmoothForm I M ℝ k)
  /-- The exterior derivative of a form of the subcomplex belongs to the subcomplex. -/
  mextDerivₗ_mem {k : ℕ} {φ : SmoothForm I M ℝ k} (hφ : φ ∈ forms k) :
    mextDerivₗ I k φ ∈ forms (k + 1)

end Defs

namespace DeRhamSubcomplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] (S : DeRhamSubcomplex I M)

/-! ### The complex, its closed and exact forms, and its cohomology -/

/-- The exterior derivative on the forms of a de Rham subcomplex. -/
def d (k : ℕ) : S.forms k →ₗ[ℝ] S.forms (k + 1) :=
  (mextDerivₗ I k).restrict fun _ ↦ S.mextDerivₗ_mem

/-- The differential of a de Rham subcomplex is the exterior derivative. -/
@[simp]
theorem coe_d {k : ℕ} (φ : S.forms k) :
    (S.d k φ : SmoothForm I M ℝ (k + 1)) = mextDerivₗ I k φ :=
  (rfl)

/-- The differential of a de Rham subcomplex squares to zero. -/
theorem d_comp_d (k : ℕ) : S.d (k + 1) ∘ₗ S.d k = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) φ.val)

/-- The cochain complex of the forms of a de Rham subcomplex. -/
def complex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (S.forms k)) (fun k ↦ ModuleCat.ofHom (S.d k))
    fun k ↦ ModuleCat.hom_ext (S.d_comp_d k)

/-- The canonical identification of the degree-`k` term with the `k`-forms of the subcomplex. -/
def complexXIso (k : ℕ) : S.complex.X k ≅ ModuleCat.of ℝ (S.forms k) :=
  Iso.refl _

/-- Under the canonical identifications of the terms, the differential of the complex is the
exterior derivative. -/
@[reassoc]
theorem complex_d (k : ℕ) :
    S.complex.d k (k + 1) ≫ (S.complexXIso (k + 1)).hom =
      (S.complexXIso k).hom ≫ ModuleCat.ofHom (S.d k) := by
  dsimp +instances [complexXIso, complex]
  simp

/-- The differential of the complex of a de Rham subcomplex, evaluated on an element. -/
theorem complex_d_apply (k : ℕ) (x : S.complex.X k) :
    S.complex.d k (k + 1) x = (S.complexXIso (k + 1)).inv (S.d k ((S.complexXIso k).hom x)) := by
  rw [(Iso.eq_comp_inv _).mpr (S.complex_d k), ModuleCat.comp_apply, ModuleCat.comp_apply,
    ConcreteCategory.hom_ofHom]

/-- The inclusion of a de Rham subcomplex into the de Rham complex, as a cochain map. -/
def ι : S.complex ⟶ deRhamComplex I M :=
  CochainComplex.ofHom (fun k ↦ (S.complexXIso k).hom ≫ ModuleCat.ofHom (S.forms k).subtype ≫
      (deRhamComplexXIso I k).inv)
    fun k ↦ by
      have hcomm : ModuleCat.ofHom (S.forms k).subtype ≫ ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k) =
          ModuleCat.ofHom (S.d k) ≫ ModuleCat.ofHom (S.forms (k + 1)).subtype := by
        ext φ : 2
        exact (S.coe_d φ).symm
      rw [(Iso.eq_comp_inv _).mpr (deRhamComplex_d I (M := M) k),
        (Iso.eq_comp_inv _).mpr (S.complex_d k)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hcomm]

/-- The inclusion of a de Rham subcomplex, on a form read through the canonical identification of
the degree-`k` term, is that form. -/
theorem ι_f_inv_apply (k : ℕ) (φ : S.forms k) :
    S.ι.f k ((S.complexXIso k).inv φ) = (deRhamComplexXIso I k).inv φ.val := by
  simp [ι]

/-- The closed forms of a de Rham subcomplex. -/
def closedForms (k : ℕ) : Submodule ℝ (SmoothForm I M ℝ k) :=
  S.forms k ⊓ TauCeti.closedForms I M k

variable {S} in
/-- A form is a closed form of a de Rham subcomplex exactly when it belongs to the subcomplex and
its exterior derivative vanishes. -/
@[simp]
theorem mem_closedForms {k : ℕ} {φ : SmoothForm I M ℝ k} :
    φ ∈ S.closedForms k ↔ φ ∈ S.forms k ∧ mextDerivₗ I k φ = 0 := by
  rw [closedForms, Submodule.mem_inf, mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- The closed forms of a de Rham subcomplex belong to it. -/
theorem closedForms_le_forms (k : ℕ) : S.closedForms k ≤ S.forms k :=
  inf_le_left

/-- The exact forms of a de Rham subcomplex: the exterior derivatives of its forms in positive
degree, and zero in degree zero. -/
def exactForms : (k : ℕ) → Submodule ℝ (SmoothForm I M ℝ k)
  | 0 => ⊥
  | k + 1 => (S.forms k).map (mextDerivₗ I k)

/-- A de Rham subcomplex has no nonzero exact forms in degree zero. -/
@[simp]
theorem exactForms_zero : S.exactForms 0 = ⊥ := (rfl)

/-- In positive degree the exact forms of a de Rham subcomplex are the exterior derivatives of its
forms. -/
@[simp]
theorem exactForms_succ (k : ℕ) : S.exactForms (k + 1) = (S.forms k).map (mextDerivₗ I k) := (rfl)

/-- The exact forms of a de Rham subcomplex are closed forms of it. -/
theorem exactForms_le_closedForms (k : ℕ) : S.exactForms k ≤ S.closedForms k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [exactForms_succ, Submodule.map_le_iff_le_comap]
    exact fun φ hφ ↦ mem_closedForms.2 ⟨S.mextDerivₗ_mem hφ,
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) φ⟩

/-- The cohomology of a de Rham subcomplex: its closed forms modulo its exact forms. -/
abbrev cohomology (k : ℕ) : Type _ :=
  S.complex.homology k

/-- A closed form of a de Rham subcomplex is a cycle of its complex. -/
theorem complex_d_eq_zero_of_mem_closedForms (k : ℕ) {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ S.closedForms k) :
    S.complex.d k (k + 1) ((S.complexXIso k).inv ⟨φ, S.closedForms_le_forms k hφ⟩) = 0 := by
  have h : S.d k ⟨φ, S.closedForms_le_forms k hφ⟩ = 0 := Subtype.ext (mem_closedForms.1 hφ).2
  rw [complex_d_apply, Iso.inv_hom_id_apply, h, map_zero]

/-- The cohomology class of a closed form of a de Rham subcomplex, the homology class of the
corresponding cycle of its complex. -/
def cohomology.mk (k : ℕ) : S.closedForms k →ₗ[ℝ] S.cohomology k :=
  S.complex.moduleCatHomologyClass (Z := S.closedForms k) (CochainComplex.next ℕ k)
    ((S.complexXIso k).inv.hom ∘ₗ Submodule.inclusion (S.closedForms_le_forms k))
    fun φ ↦ by
      rw [LinearMap.comp_apply]
      exact S.complex_d_eq_zero_of_mem_closedForms k φ.property

/-- The class map of a de Rham subcomplex is the homology class map of the inclusion of its closed
forms into its complex. -/
theorem cohomology.mk_eq_moduleCatHomologyClass (k : ℕ) :
    cohomology.mk S k =
      S.complex.moduleCatHomologyClass (Z := S.closedForms k) (CochainComplex.next ℕ k)
        ((S.complexXIso k).inv.hom ∘ₗ Submodule.inclusion (S.closedForms_le_forms k))
        fun φ ↦ by
          rw [LinearMap.comp_apply]
          exact S.complex_d_eq_zero_of_mem_closedForms k φ.property :=
  (rfl)

/-- Every cohomology class of a de Rham subcomplex is represented by a closed form. -/
theorem cohomology.mk_surjective (k : ℕ) : Function.Surjective (cohomology.mk S k) := by
  refine S.complex.moduleCatHomologyClass_surjective _ _ _ fun x hx ↦ ?_
  rw [complex_d_apply, ← map_zero (S.complexXIso (k + 1)).inv.hom] at hx
  have h := (S.complexXIso (k + 1)).toLinearEquiv.symm.injective hx
  exact ⟨⟨(S.complexXIso k).hom x, mem_closedForms.2 ⟨Subtype.property _, congrArg Subtype.val h⟩⟩,
    Iso.hom_inv_id_apply (S.complexXIso k) x⟩

variable {S}

/-- A closed form of a de Rham subcomplex represents zero exactly when it is exact in the
subcomplex. -/
@[simp]
theorem cohomology.mk_eq_zero_iff {k : ℕ} {φ : S.closedForms k} :
    cohomology.mk S k φ = 0 ↔ (φ : SmoothForm I M ℝ k) ∈ S.exactForms k := by
  cases k with
  | zero =>
    rw [cohomology.mk, S.complex.moduleCatHomologyClass_eq_zero_iff _ _ _
      CochainComplex.prev_nat_zero, exactForms_zero, Submodule.mem_bot,
      S.complex.shape 0 0 (by simp)]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, exists_const]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (S.complexXIso 0).toLinearEquiv.symm.injective ((map_zero _).trans h)
      exact (congrArg Subtype.val h').symm
    · rw [show φ = 0 from Subtype.ext h, map_zero]
  | succ k =>
    rw [cohomology.mk, S.complex.moduleCatHomologyClass_eq_zero_iff _ _ _
      (CochainComplex.prev_nat_succ k), exactForms_succ, Submodule.mem_map]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨(S.complexXIso k).hom y, Subtype.property _, ?_⟩,
      fun ⟨β, hβ, hdβ⟩ ↦ ⟨(S.complexXIso k).inv ⟨β, hβ⟩, ?_⟩⟩
    · rw [complex_d_apply] at hy
      exact congrArg Subtype.val ((S.complexXIso (k + 1)).toLinearEquiv.symm.injective hy)
    · rw [complex_d_apply, Iso.inv_hom_id_apply]
      exact congrArg _ (Subtype.ext hdβ)

variable (S) in
/-- The kernel of the class map of a de Rham subcomplex consists of the exact forms of the
subcomplex. -/
theorem cohomology.ker_mk (k : ℕ) :
    LinearMap.ker (cohomology.mk S k) = (S.exactForms k).comap (S.closedForms k).subtype :=
  Submodule.ext fun _ ↦ cohomology.mk_eq_zero_iff

/-- Two closed forms of a de Rham subcomplex have the same class exactly when they differ by an
exact form of the subcomplex. -/
theorem cohomology.mk_eq_mk_iff {k : ℕ} {φ ψ : S.closedForms k} :
    cohomology.mk S k φ = cohomology.mk S k ψ ↔
      (φ - ψ : SmoothForm I M ℝ k) ∈ S.exactForms k := by
  rw [← sub_eq_zero, ← map_sub, cohomology.mk_eq_zero_iff, Submodule.coe_sub]

/-- Adding the exterior derivative of a form of a de Rham subcomplex does not change the class. -/
theorem cohomology.mk_eq_mk_of_eq_add_mextDerivₗ {k : ℕ} {φ ψ : S.closedForms (k + 1)}
    {β : SmoothForm I M ℝ k} (hβ : β ∈ S.forms k)
    (h : (ψ : SmoothForm I M ℝ (k + 1)) = φ + mextDerivₗ I k β) :
    cohomology.mk S (k + 1) ψ = cohomology.mk S (k + 1) φ := by
  rw [cohomology.mk_eq_mk_iff, h, add_sub_cancel_left, exactForms_succ]
  exact Submodule.mem_map_of_mem hβ

/-! ### The full subcomplex -/

/-- The full de Rham complex of `M`, as a subcomplex of itself. -/
instance : Top (DeRhamSubcomplex I M) :=
  ⟨⟨fun _ ↦ ⊤, fun _ ↦ Submodule.mem_top⟩⟩

/-- Every form belongs to the full subcomplex. -/
@[simp]
theorem top_forms (k : ℕ) : (⊤ : DeRhamSubcomplex I M).forms k = ⊤ :=
  (rfl)

/-- The closed forms of the full subcomplex are the closed forms. -/
@[simp]
theorem closedForms_top (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).closedForms k = TauCeti.closedForms I M k :=
  Submodule.ext fun φ ↦ by
    rw [mem_closedForms, mem_closedForms_iff_mextDerivₗ_eq_zero, top_forms]
    exact and_iff_right Submodule.mem_top

/-- The exact forms of the full subcomplex are the exact forms. -/
@[simp]
theorem exactForms_top (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).exactForms k = TauCeti.exactForms I M k := by
  cases k with
  | zero => rw [exactForms_zero, TauCeti.exactForms_zero]
  | succ k => rw [exactForms_succ, TauCeti.exactForms_succ, top_forms, Submodule.map_top]

variable (I M) in
/-- **The cohomology of the full subcomplex is de Rham cohomology.** Both are the closed forms
modulo the exact forms, so the two class maps identify their codomains. -/
def topCohomologyEquiv (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).cohomology k ≃ₗ[ℝ] deRhamCohomology I M k :=
  (cohomology.mk (⊤ : DeRhamSubcomplex I M) k).equivOfSurjectiveOfKerEq
    (deRhamCohomology.mk I k ∘ₗ (LinearEquiv.ofEq _ _ (closedForms_top k)).toLinearMap)
    (cohomology.mk_surjective _ k)
    ((deRhamCohomology.mk_surjective I k).comp
      (LinearEquiv.ofEq _ _ (closedForms_top k)).surjective)
    (Submodule.ext fun φ ↦ by
      simp only [LinearMap.mem_ker, cohomology.mk_eq_zero_iff, exactForms_top, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, Function.comp_apply, deRhamCohomology.mk_eq_zero_iff,
        LinearEquiv.coe_ofEq_apply])

/-- The isomorphism of `TauCeti.DeRhamSubcomplex.topCohomologyEquiv` sends the class of a closed
form to its de Rham class. -/
@[simp]
theorem topCohomologyEquiv_mk (k : ℕ) (φ : (⊤ : DeRhamSubcomplex I M).closedForms k) :
    topCohomologyEquiv I M k (cohomology.mk (⊤ : DeRhamSubcomplex I M) k φ) =
      deRhamCohomology.mk I k ⟨φ, (closedForms_top (I := I) (M := M) k).le φ.property⟩ := by
  rw [topCohomologyEquiv, LinearMap.equivOfSurjectiveOfKerEq_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply _ φ))

/-- The inverse of `TauCeti.DeRhamSubcomplex.topCohomologyEquiv` sends the de Rham class of a closed
form to its class in the cohomology of the full subcomplex. -/
@[simp]
theorem topCohomologyEquiv_symm_mk (k : ℕ) (φ : TauCeti.closedForms I M k) :
    (topCohomologyEquiv I M k).symm (deRhamCohomology.mk I k φ) =
      cohomology.mk (⊤ : DeRhamSubcomplex I M) k ⟨φ, (closedForms_top k).ge φ.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, topCohomologyEquiv_mk]

/-! ### Functoriality -/

section Map

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M'] {T : DeRhamSubcomplex I' M'}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' 2 M''] {U : DeRhamSubcomplex I'' M''}

/-- Pullback of the closed forms of a de Rham subcomplex `T` of `M'` along a smooth map
`f : M → M'` that pulls the forms of `T` back to forms of the subcomplex `S` of `M`. -/
def closedFormsPullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) :
    T.closedForms k →ₗ[ℝ] S.closedForms k :=
  (SmoothForm.mpullback f hf).restrict fun φ hφ ↦ by
    rw [mem_closedForms] at hφ ⊢
    exact ⟨hfS k hφ.1, by rw [SmoothForm.mextDerivₗ_mpullback, hφ.2, map_zero]⟩

/-- The pullback of a closed form of a de Rham subcomplex is its pullback as a smooth form. -/
@[simp]
theorem coe_closedFormsPullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) (φ : T.closedForms k) :
    (closedFormsPullback f hf hfS k φ : SmoothForm I M ℝ k) = SmoothForm.mpullback f hf φ :=
  (rfl)

private theorem ker_mk_le_ker_comp_closedFormsPullback (f : M → M')
    (hf : ContMDiff I I' ∞ f)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) :
    LinearMap.ker (cohomology.mk T k) ≤
      LinearMap.ker (cohomology.mk S k ∘ₗ closedFormsPullback f hf hfS k) := by
  intro φ hφ
  rw [LinearMap.mem_ker, cohomology.mk_eq_zero_iff] at hφ
  rw [LinearMap.mem_ker, LinearMap.comp_apply, cohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ ⊢
    rw [coe_closedFormsPullback, hφ, map_zero]
  | succ k =>
    rw [exactForms_succ, Submodule.mem_map] at hφ ⊢
    obtain ⟨β, hβ, hdβ⟩ := hφ
    exact ⟨_, hfS k hβ, by
      rw [SmoothForm.mextDerivₗ_mpullback, hdβ, coe_closedFormsPullback]⟩

/-- **Functoriality of the cohomology of de Rham subcomplexes.** A smooth map `f : M → M'` that
pulls the forms of a subcomplex `T` of `M'` back to forms of a subcomplex `S` of `M` induces a
linear map from the cohomology of `T` to that of `S`. -/
def map (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) :
    T.cohomology k →ₗ[ℝ] S.cohomology k :=
  (cohomology.mk T k).liftOfSurjective (R := ℝ) (M := T.closedForms k)
    (M₂ := T.cohomology k) (M₃ := S.cohomology k) (cohomology.mk_surjective T k)
    ⟨cohomology.mk S k ∘ₗ closedFormsPullback f hf hfS k,
      ker_mk_le_ker_comp_closedFormsPullback f hf hfS k⟩

/-- The induced map sends the class of a closed form to the class of its pullback. -/
@[simp]
theorem map_mk (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) (φ : T.closedForms k) :
    map f hf hfS k (cohomology.mk T k φ) =
      cohomology.mk S k (closedFormsPullback f hf hfS k φ) := by
  rw [map, LinearMap.equivOfSurjective_apply, LinearMap.comp_apply]

/-- The identity induces the identity on the cohomology of a de Rham subcomplex. -/
@[simp]
theorem map_id (hS : ∀ k, MapsTo (SmoothForm.mpullback (I := I) (I' := I) (F := ℝ) (k := k)
    (id : M → M) contMDiff_id) (S.forms k) (S.forms k)) (k : ℕ) :
    map (S := S) (T := S) id contMDiff_id hS k = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := cohomology.mk_surjective S k c
  rw [map_mk, LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- The map induced by a composite is the composite of the induced maps, in the other order. -/
theorem map_comp (f : M → M') (g : M' → M'') (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k))
    (hgT : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) g hg)
      (U.forms k) (T.forms k))
    (hgf : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) (g ∘ f) (hg.comp hf))
      (U.forms k) (S.forms k))
    (k : ℕ) : map (g ∘ f) (hg.comp hf) hgf k = map f hf hfS k ∘ₗ map g hg hgT k := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := cohomology.mk_surjective U k c
  rw [LinearMap.comp_apply, map_mk, map_mk, map_mk]
  exact congrArg _ (Subtype.ext (SmoothForm.mpullback_mpullback f g hf hg _).symm)

/-- Equal smooth maps induce the same map on the cohomology of de Rham subcomplexes. -/
theorem map_congr {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g) (h : f = g)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k))
    (hgS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) g hg)
      (T.forms k) (S.forms k)) (k : ℕ) :
    map f hf hfS k = map g hg hgS k := by
  subst h
  rfl

/-- The pullback along `f` of a closed form on `M'` is a closed form of `S`, if `f` pulls every
form back to a form of `S`. -/
theorem mpullback_mem_closedForms {f : M → M'} {hf : ContMDiff I I' ∞ f} {k : ℕ}
    (h : ∀ β : SmoothForm I' M' ℝ k, SmoothForm.mpullback f hf β ∈ S.forms k)
    (φ : TauCeti.closedForms I' M' k) : SmoothForm.mpullback f hf φ.val ∈ S.closedForms k :=
  mem_closedForms.2 ⟨h φ.val, closedForms.coe_mpullback f hf k φ ▸
    (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 (closedForms.mpullback f hf k φ).property⟩

/-- **Closed forms descend along a pullback bijection.** If pullback along `f` maps the forms of `T`
of degree `k` onto those of `S` and is injective on the forms of `T` of degree `k + 1`, every closed
form of `S` of degree `k` is the pullback of a closed form of `T`. -/
theorem exists_mem_closedForms_mpullback_eq (f : M → M') (hf : ContMDiff I I' ∞ f) {k : ℕ}
    (hsurj : SurjOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) (T.forms k) (S.forms k))
    (hinj : InjOn (SmoothForm.mpullback (F := ℝ) (k := k + 1) f hf) (T.forms (k + 1)))
    {ψ : SmoothForm I M ℝ k} (hψ : ψ ∈ S.closedForms k) :
    ∃ φ ∈ T.closedForms k, SmoothForm.mpullback f hf φ = ψ := by
  obtain ⟨hψ, hdψ⟩ := mem_closedForms.1 hψ
  obtain ⟨φ, hφ, rfl⟩ := hsurj hψ
  refine ⟨φ, mem_closedForms.2 ⟨hφ, ?_⟩, rfl⟩
  -- `d φ` pulls back to `d ψ = 0`, and pullback is injective on the forms of `T`.
  refine hinj (T.mextDerivₗ_mem hφ) (T.forms (k + 1)).zero_mem ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, hdψ, map_zero]

/-- If pullback along `f` is a bijection from the forms of `T` onto the forms of `S` in every
degree, every closed form of `S` is the pullback of a closed form of `T`. -/
theorem exists_mem_closedForms_mpullback_eq_of_bijOn (f : M → M') (hf : ContMDiff I I' ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) {k : ℕ} {ψ : SmoothForm I M ℝ k} (hψ : ψ ∈ S.closedForms k) :
    ∃ φ ∈ T.closedForms k, SmoothForm.mpullback f hf φ = ψ :=
  exists_mem_closedForms_mpullback_eq f hf (h k).surjOn (h (k + 1)).injOn hψ

/-- If pullback along `f` is a bijection from the forms of `T` onto the forms of `S` in every
degree, it is bijective on cohomology. -/
theorem map_bijective_of_bijOn (f : M → M') (hf : ContMDiff I I' ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) :
    Function.Bijective (map f hf (fun k ↦ (h k).mapsTo) k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := cohomology.mk_surjective T k c
    have hφ := (mem_closedForms.1 φ.property).1
    rw [map_mk, cohomology.mk_eq_zero_iff, coe_closedFormsPullback] at hc
    rw [cohomology.mk_eq_zero_iff]
    cases k with
    | zero =>
      rw [exactForms_zero, Submodule.mem_bot] at hc ⊢
      exact (h 0).injOn hφ (T.forms 0).zero_mem (hc.trans (map_zero _).symm)
    | succ k =>
      rw [exactForms_succ, Submodule.mem_map] at hc ⊢
      obtain ⟨β, hβ, hdβ⟩ := hc
      -- Lift the primitive; its derivative is the given form because pullback is injective.
      obtain ⟨γ, hγ, rfl⟩ := (h k).surjOn hβ
      refine ⟨γ, hγ, (h (k + 1)).injOn (T.mextDerivₗ_mem hγ) hφ ?_⟩
      rw [← SmoothForm.mextDerivₗ_mpullback, hdβ]
  · obtain ⟨ψ, rfl⟩ := cohomology.mk_surjective S k c
    obtain ⟨φ, hφ, hφψ⟩ := exists_mem_closedForms_mpullback_eq_of_bijOn f hf h ψ.property
    refine ⟨cohomology.mk T k ⟨φ, hφ⟩, ?_⟩
    rw [map_mk]
    exact congrArg _ (Subtype.ext hφψ)

/-- A smooth map whose pullback is a bijection from the forms of a de Rham subcomplex `T` onto
the forms of a de Rham subcomplex `S` in every degree induces an isomorphism on cohomology. -/
def equivOfBijOn (f : M → M') (hf : ContMDiff I I' ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) :
    T.cohomology k ≃ₗ[ℝ] S.cohomology k :=
  LinearEquiv.ofBijective _ (map_bijective_of_bijOn f hf h k)

/-- The isomorphism induced by a map whose pullback is bijective on forms is the induced map. -/
@[simp]
theorem equivOfBijOn_apply (f : M → M') (hf : ContMDiff I I' ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k)) (k : ℕ) (c : T.cohomology k) :
    equivOfBijOn f hf h k c = map f hf (fun k ↦ (h k).mapsTo) k c :=
  (rfl)

end Map

/-! ### Homotopy invariance -/

section Homotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S : DeRhamSubcomplex I M}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M'] {T : DeRhamSubcomplex I' M'}

/-- **Homotopy invariance of the cohomology of de Rham subcomplexes.** Let `F : M × [0, 1] → M'` be
a smooth homotopy from `f` to `g`, both pulling the forms of `T` back to forms of `S`. If the
homotopy operator `φ ↦ h (F^* φ)` carries forms of `T` to forms of `S`, then `f` and `g` induce the
same map on cohomology. -/
theorem map_eq_of_homotopy {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (hfS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) f hf)
      (T.forms k) (S.forms k))
    (hgS : ∀ k, MapsTo (SmoothForm.mpullback (F := ℝ) (k := k) g hg)
      (T.forms k) (S.forms k))
    {F : M × Icc (0 : ℝ) 1 → M'} (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = g x)
    (hFS : ∀ k, ∀ φ ∈ T.forms (k + 1),
      homotopyOperatorₗ (SmoothForm.mpullback F hF φ) ∈ S.forms k) (k : ℕ) :
    map f hf hfS k = map g hg hgS k := by
  obtain rfl : (fun x ↦ F (x, 0)) = f := funext h₀
  obtain rfl : (fun x ↦ F (x, 1)) = g := funext h₁
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := cohomology.mk_surjective T k c
  obtain ⟨hφT, hdφ⟩ := mem_closedForms.1 φ.property
  have hφ : mextDeriv φ.val.val = 0 := by
    rw [← mextDerivₗ_apply, hdφ, ZeroMemClass.coe_zero]
  rw [map_mk, map_mk]
  cases k with
  | zero =>
    -- In degree zero the two pullbacks agree, by the fundamental theorem of calculus.
    refine congrArg _ (Subtype.ext (Subtype.ext ?_))
    have h := homotopyOperator_mpullback_mextDeriv_eq_sub (hF.of_le (by simp))
      (φ.val.isSmoothForm.of_le (by simp))
    rw [hφ, map_zero, homotopyOperator_zero, eq_comm, sub_eq_zero] at h
    rw [coe_closedFormsPullback, coe_closedFormsPullback, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, h]
  | succ k =>
    refine (cohomology.mk_eq_mk_of_eq_add_mextDerivₗ (hFS k _ hφT) (Subtype.ext ?_)).symm
    have h := mextDeriv_homotopyOperator_mpullback (hF.of_le (by simp))
      (φ.val.isSmoothForm.of_le (by simp)) hφ
    rw [Submodule.coe_add, mextDerivₗ_apply, homotopyOperatorₗ_apply, SmoothForm.coe_mpullback, h,
      coe_closedFormsPullback, coe_closedFormsPullback, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, add_sub_cancel]

end Homotopy

end DeRhamSubcomplex

end TauCeti
