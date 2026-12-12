/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Splitting
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The isotropic quotient `δ^⊥ / ℤδ` of an integral lattice

Given an integral lattice `L` and a vector `δ : L`, the radical quotient of the restriction
`L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))` is an integral lattice `L.isotropicQuotient δ`
with nondegenerate bilinear form. When `L` is nondegenerate and `δ` is primitive and isotropic
(`L.integralForm δ δ = 0`):

* the kernel of `L.isotropicQuotientMap δ : δ^⊥ → L.isotropicQuotient δ` is `ℤ δ`, so
  `L.isotropicQuotient δ` identifies with `δ^⊥ / ℤδ`;
* `rank (L.isotropicQuotient δ) + 2 = rank L`;
* if `L` is unimodular, `L.isotropicQuotient δ` is unimodular;
* for any sublattice `M` with `δ ∈ M ≤ δ^⊥`, the torsion subgroup of `L / M` has the same
  cardinality as the torsion subgroup of `(L.isotropicQuotient δ) / Mbar`, where `Mbar` is the
  image of `M` in `L.isotropicQuotient δ`.

## Main declarations

* `TauCeti.IntegralLattice.isotropicQuotient`: the radical quotient of `δ^⊥`, which identifies
  with `δ^⊥ / ℤδ` when `L` is nondegenerate and `δ` is primitive.
* `TauCeti.IntegralLattice.isotropicQuotientMap`: the canonical projection `δ^⊥ →ₗ[ℤ] E`.
* `TauCeti.IntegralLattice.ker_isotropicQuotientMap`: under nondegeneracy and primitivity, the
  kernel is `ℤ δ`.
* `TauCeti.IntegralLattice.finrank_isotropicQuotient_add_two`: `rank E + 2 = rank L`.
* `TauCeti.IntegralLattice.isUnimodular_isotropicQuotient`: unimodularity passes to `E`.
* `TauCeti.IntegralLattice.isotropicQuotientQuotEquiv` and
  `TauCeti.IntegralLattice.natCard_torsion_quotient_isotropicQuotient`: identifying `#Tor(L / M)`
  with `#Tor(E / Mbar)` for `δ ∈ M ≤ δ^⊥`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The radical quotient of `L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))`. When `L` is
nondegenerate and `δ` is primitive (`ker_isotropicQuotientMap`), this identifies with
`δ^⊥ / ℤδ`. -/
noncomputable abbrev isotropicQuotient (L : IntegralLattice V) (δ : L) :
    IntegralLattice ((ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ δ)) ⧸
      (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical) :=
  (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radicalQuotient

/-- The canonical projection `δ^⊥ →ₗ[ℤ] L.isotropicQuotient δ`. -/
noncomputable def isotropicQuotientMap (L : IntegralLattice V) (δ : L) :
    L.integralForm.orthogonal (ℤ ∙ δ) →ₗ[ℤ] L.isotropicQuotient δ :=
  (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radicalQuotientMap.comp
    (L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ δ))).toLinearMap

theorem isotropicQuotientMap_surjective (L : IntegralLattice V) (δ : L) :
    Function.Surjective (L.isotropicQuotientMap δ) :=
  (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radicalQuotientMap_surjective.comp
    (L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ δ))).surjective

@[simp] theorem integralForm_isotropicQuotientMap (L : IntegralLattice V) (δ : L)
    (x y : L.integralForm.orthogonal (ℤ ∙ δ)) :
    (L.isotropicQuotient δ).integralForm
        (L.isotropicQuotientMap δ x) (L.isotropicQuotientMap δ y) =
      L.integralForm x y := by
  rw [isotropicQuotientMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, integralForm_radicalQuotientMap, integralForm_restrictCarrierEquiv]

@[simp] theorem integralNorm_isotropicQuotientMap (L : IntegralLattice V) (δ : L)
    (x : L.integralForm.orthogonal (ℤ ∙ δ)) :
    (L.isotropicQuotient δ).integralNorm (L.isotropicQuotientMap δ x) = L.integralNorm x := by
  simp only [integralNorm_apply, integralForm_isotropicQuotientMap]

@[simp] theorem isotropicQuotientMap_self (L : IntegralLattice V) {δ : L}
    (h0 : L.integralForm δ δ = 0) :
    L.isotropicQuotientMap δ ⟨δ, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hz ↦ by
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
        simp [h0]⟩ = 0 := by
  rw [isotropicQuotientMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, mem_radical_iff]
  intro y
  refine TensorProduct.inductionOn y (fun q z ↦ ?_)
    (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
  rw [coe_restrictCarrierEquiv_apply, L.restrict_form, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    (z.property δ (Submodule.mem_span_singleton_self δ)), zero_smul]

instance instIsNondegenerateIsotropicQuotient (L : IntegralLattice V) (δ : L) :
    (L.isotropicQuotient δ).IsNondegenerate :=
  ⟨(L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).nondegenerate_radicalQuotient⟩

/-- If every vector in `δ^⊥` has even norm in `L`, then `L.isotropicQuotient δ` is even. -/
theorem isEven_isotropicQuotient (L : IntegralLattice V) (δ : L)
    (heven : ∀ x ∈ L.integralForm.orthogonal (ℤ ∙ δ), Even (L.integralNorm x)) :
    (L.isotropicQuotient δ).IsEven :=
  ((L.isEven_restrict_iff (L.integralForm.orthogonal (ℤ ∙ δ))).mpr
    fun x ↦ heven x x.property).radicalQuotient

/-- When `L` is nondegenerate and `δ` is primitive, the kernel of `isotropicQuotientMap` is
exactly `ℤ δ` inside `δ^⊥`. -/
theorem ker_isotropicQuotientMap (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : IsPrimitive δ) :
    LinearMap.ker (L.isotropicQuotientMap δ) =
      (ℤ ∙ δ).comap (L.integralForm.orthogonal (ℤ ∙ δ)).subtype := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  rw [isotropicQuotientMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, mem_radical_iff]
  constructor
  · intro hrad
    have hx_orth : x ∈ L.integralForm.orthogonal (L.integralForm.orthogonal (ℤ ∙ δ)) := by
      intro z hz
      have hz' := hrad (L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ δ)) ⟨z, hz⟩)
      rw [coe_restrictCarrierEquiv_apply, coe_restrictCarrierEquiv_apply, L.restrict_form,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, Submodule.coe_mk, Submodule.coe_mk] at hz'
      simp only [mul_one, zsmul_eq_mul, Int.cast_eq_zero] at hz'
      exact (L.isSymm_integralForm.eq z x).trans hz'
    obtain ⟨k, hk, hkx⟩ := (L.mem_orthogonal_orthogonal_iff (ℤ ∙ δ) x).mp hx_orth
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hkx
    obtain ⟨φ, hφ⟩ := isPrimitive_def.mp hδ
    have hak : a = k * φ x := by
      have := congrArg φ ha
      simpa [map_zsmul, smul_eq_mul, hφ] using this
    have hkx' : k • x = k • (φ x • δ) := by
      rw [← ha, hak, mul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨φ x, (smul_right_injective L hk hkx').symm⟩
  · intro hxd y
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hxd
    refine TensorProduct.inductionOn y (fun q z ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
    rw [coe_restrictCarrierEquiv_apply, L.restrict_form, LinearMap.BilinForm.baseChange_tmul,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, Submodule.coe_mk,
      ← hk, map_zsmul, LinearMap.smul_apply, z.property δ (Submodule.mem_span_singleton_self δ),
      smul_zero, zero_smul]

/-- In a nondegenerate lattice, a vector of `δ^⊥` maps to zero in `L.isotropicQuotient δ` if and
only if it is an integer multiple of primitive `δ`. -/
theorem isotropicQuotientMap_eq_zero_iff (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : IsPrimitive δ) (x : L.integralForm.orthogonal (ℤ ∙ δ)) :
    L.isotropicQuotientMap δ x = 0 ↔ (x : L) ∈ ℤ ∙ δ := by
  simpa only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype] using
    SetLike.ext_iff.mp (L.ker_isotropicQuotientMap hδ) x

/-- When `L` is nondegenerate and `δ` is primitive and isotropic,
`rank (L.isotropicQuotient δ) + 2 = rank L`. -/
theorem finrank_isotropicQuotient_add_two (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : IsPrimitive δ) (h0 : L.integralForm δ δ = 0) :
    Module.finrank ℤ (L.isotropicQuotient δ) + 2 = Module.finrank ℤ L := by
  have hne : L.integralForm δ ≠ 0 := fun h ↦
    hδ.ne_zero (((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1 δ
      fun y ↦ DFunLike.congr_fun h y)
  have hperp := L.finrank_orthogonal_span_singleton_add_one δ hne
  have hr := (LinearMap.ker (L.isotropicQuotientMap δ)).finrank_quotient_add_finrank
  rw [((L.isotropicQuotientMap δ).quotKerEquivOfSurjective
      (L.isotropicQuotientMap_surjective δ)).finrank_eq] at hr
  have hle : ℤ ∙ δ ≤ L.integralForm.orthogonal (ℤ ∙ δ) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr fun z hz ↦ by
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp [h0])
  have hli : LinearIndependent ℤ (fun _ : Unit ↦ δ) :=
    Fintype.linearIndependent_iff.mpr fun c hc _ ↦
      (smul_eq_zero.mp (by simpa using hc)).resolve_right hδ.ne_zero
  have hspan_eq : Submodule.span ℤ (Set.range (fun _ : Unit ↦ δ)) = ℤ ∙ δ := by
    simp [Set.range_const]
  have hrank_span : Module.finrank ℤ (ℤ ∙ δ) = 1 := by
    rw [← hspan_eq, Module.finrank_eq_card_basis (Basis.span hli), Fintype.card_unique]
  have hker : Module.finrank ℤ (LinearMap.ker (L.isotropicQuotientMap δ)) = 1 := by
    rw [L.ker_isotropicQuotientMap hδ]
    exact (Submodule.submoduleOfEquivOfLe hle).finrank_eq.trans hrank_span
  omega

private theorem orthogonal_pair_le_orthogonal_span_singleton (L : IntegralLattice V) (δ e : L) :
    L.integralForm.orthogonal (span ℤ (Set.range ![δ, e])) ≤
      L.integralForm.orthogonal (ℤ ∙ δ) :=
  fun _ hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hz ↦ by
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_zsmul, LinearMap.smul_apply,
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) δ (subset_span ⟨0, rfl⟩), smul_zero]

private theorem sub_smul_mem_orthogonal_pair (L : IntegralLattice V) {δ e : L}
    (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1)
    {x : L} (hx : x ∈ L.integralForm.orthogonal (ℤ ∙ δ)) :
    x - L.integralForm e x • δ ∈ L.integralForm.orthogonal (span ℤ (Set.range ![δ, e])) := by
  rw [LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span, Set.forall_mem_range,
    Fin.forall_fin_two]
  exact ⟨by simp [hx δ (Submodule.mem_span_singleton_self δ), h0],
    by simp [L.isSymm_integralForm.eq e δ, he]⟩

private theorem isotropicQuotientMap_sub_smul (L : IntegralLattice V) {δ e : L}
    (h0 : L.integralForm δ δ = 0) {x : L} (hx : x ∈ L.integralForm.orthogonal (ℤ ∙ δ)) :
    L.isotropicQuotientMap δ
        ⟨x - L.integralForm e x • δ, fun z hz ↦ by
          obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
          simp [hx δ (Submodule.mem_span_singleton_self δ), h0]⟩ =
      L.isotropicQuotientMap δ ⟨x, hx⟩ := by
  have hδp : δ ∈ L.integralForm.orthogonal (ℤ ∙ δ) := fun z hz ↦ by
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp [h0]
  have hsub : (⟨x - L.integralForm e x • δ, fun z hz ↦ by
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp [hx δ (Submodule.mem_span_singleton_self δ), h0]⟩ :
        L.integralForm.orthogonal (ℤ ∙ δ)) =
      ⟨x, hx⟩ - L.integralForm e x • ⟨δ, hδp⟩ := Subtype.ext rfl
  rw [hsub, map_sub, map_zsmul, L.isotropicQuotientMap_self h0, smul_zero, sub_zero]

private theorem injective_isotropicQuotientMap_perp (L : IntegralLattice V) [L.IsNondegenerate]
    {δ e : L} (he : L.integralForm δ e = 1) :
    Function.Injective
      ((L.isotropicQuotientMap δ).comp
        (Submodule.inclusion (L.orthogonal_pair_le_orthogonal_span_singleton δ e))) := by
  refine (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun ⟨x, hxP⟩ hfx ↦ ?_)
  have hrad : (L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ δ))
      ⟨x, L.orthogonal_pair_le_orthogonal_span_singleton δ e hxP⟩ :
      ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ δ)) ∈
      (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical :=
    (radicalQuotientMap_eq_zero_iff _ _).mp hfx
  have hx_pair : L.integralForm x e = 0 := (L.isSymm_integralForm.eq _ _).trans
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hxP) _ (subset_span ⟨1, rfl⟩))
  exact Subtype.ext <| ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1 x fun y ↦
    Int.cast_injective (α := ℚ) <| by
      have hy' : y - L.integralForm δ y • e ∈ L.integralForm.orthogonal (ℤ ∙ δ) :=
        fun z hz ↦ by
          obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
          simp [he]
      have hmem := (mem_radical_iff (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))) _).mp hrad
        (L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ δ)) ⟨_, hy'⟩)
      rw [← integralForm_cast, integralForm_restrictCarrierEquiv] at hmem
      rw [integralForm_cast, Int.cast_zero]
      simpa [hx_pair] using hmem

/-- An isotropic vector `δ` and a partner `e` with `δ · e = 1` give a linear equivalence
`⟨δ, e⟩^⊥ ≃ₗ[ℤ] L.isotropicQuotient δ`. -/
noncomputable def perpIsotropicQuotientEquiv (L : IntegralLattice V) [L.IsNondegenerate]
    {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    L.integralForm.orthogonal (span ℤ (Set.range ![δ, e])) ≃ₗ[ℤ] L.isotropicQuotient δ := by
  refine LinearEquiv.ofBijective
    ((L.isotropicQuotientMap δ).comp
      (Submodule.inclusion (L.orthogonal_pair_le_orthogonal_span_singleton δ e)))
    ⟨L.injective_isotropicQuotientMap_perp he, fun q ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := L.isotropicQuotientMap_surjective δ q
  refine ⟨⟨_, L.sub_smul_mem_orthogonal_pair h0 he hx⟩, ?_⟩
  rw [LinearMap.comp_apply, Submodule.inclusion_apply]
  exact L.isotropicQuotientMap_sub_smul h0 hx

/-- An isotropic vector `δ` and a partner `e` with `δ · e = 1` give an isometry from the
rationalized restriction of `⟨δ, e⟩^⊥` onto `L.isotropicQuotient δ`. -/
noncomputable def perpIsotropicQuotientIsometry (L : IntegralLattice V) [L.IsNondegenerate]
    {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    Isometry
      (ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal
        (span ℤ (Set.range ![δ, e])))) (L.isSymm_integralForm.restrict _))
      (L.isotropicQuotient δ) := by
  refine Isometry.ofCarrierEquiv
    ((ofIntegralForm.carrierEquiv _ _).symm.trans (L.perpIsotropicQuotientEquiv h0 he))
    fun x y ↦ ?_
  obtain ⟨x', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective x
  obtain ⟨y', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective y
  rw [ofIntegralForm.integralForm_carrierEquiv, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact L.integralForm_isotropicQuotientMap δ
    ⟨x'.val, L.orthogonal_pair_le_orthogonal_span_singleton δ e x'.property⟩
    ⟨y'.val, L.orthogonal_pair_le_orthogonal_span_singleton δ e y'.property⟩

/-- When `L` is unimodular and `δ` is primitive and isotropic, `L.isotropicQuotient δ` is
unimodular. -/
theorem isUnimodular_isotropicQuotient (L : IntegralLattice V) (hL : L.IsUnimodular)
    {δ : L} (hδ : IsPrimitive δ) (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).IsUnimodular := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one hδ
  have hsplit := L.orthogonalSplittingIsometry (span ℤ (Set.range ![δ, e]))
    (L.bijective_restrict_span_pair h0 he)
  exact (L.perpIsotropicQuotientIsometry h0 he).isUnimodular_iff.mp
    ((isUnimodular_orthogonalSum_iff _ _).mp (hsplit.isUnimodular_iff.mpr hL)).2

/-- For a primitive `δ` in a nondegenerate lattice and any submodule `M` with `δ ∈ M`,
`δ^⊥ / (M ∩ δ^⊥)` is linearly equivalent to `(L.isotropicQuotient δ) / Mbar`. -/
noncomputable def isotropicQuotientQuotEquiv (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : IsPrimitive δ) (M : Submodule ℤ L) (hδM : δ ∈ M) :
    (L.integralForm.orthogonal (ℤ ∙ δ) ⧸ M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))) ≃ₗ[ℤ]
      (L.isotropicQuotient δ ⧸
        (M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))).map (L.isotropicQuotientMap δ)) := by
  let P := L.integralForm.orthogonal (ℤ ∙ δ)
  let M_in_P := M.submoduleOf P
  let Mbar := M_in_P.map (L.isotropicQuotientMap δ)
  have hle : M_in_P ≤ comap (L.isotropicQuotientMap δ) Mbar :=
    Submodule.le_comap_map (L.isotropicQuotientMap δ) M_in_P
  have hker_le : LinearMap.ker (L.isotropicQuotientMap δ) ≤ M_in_P := by
    rw [L.ker_isotropicQuotientMap hδ]
    exact Submodule.comap_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hδM))
  have hinj : Function.Injective (Submodule.mapQ M_in_P Mbar (L.isotropicQuotientMap δ) hle) :=
    (Submodule.mapQ_injective_iff M_in_P Mbar (L.isotropicQuotientMap δ) hle).mpr <| by
      rw [Submodule.comap_map_eq_self hker_le]
  exact LinearEquiv.ofBijective (Submodule.mapQ M_in_P Mbar (L.isotropicQuotientMap δ) hle)
    ⟨hinj, Submodule.mapQ_surjective M_in_P Mbar (L.isotropicQuotientMap δ) hle
      (L.isotropicQuotientMap_surjective δ)⟩

/-- For any `δ : L` and any submodule `M ≤ δ^⊥`, the torsion submodule of `L / M` is
linearly equivalent to the torsion submodule of `δ^⊥ / M`. -/
noncomputable def torsionQuotientOrthogonalEquiv (L : IntegralLattice V) (δ : L)
    (M : Submodule ℤ L) (hM : M ≤ L.integralForm.orthogonal (ℤ ∙ δ)) :
    Submodule.torsion ℤ (L ⧸ M) ≃ₗ[ℤ]
      Submodule.torsion ℤ
        (L.integralForm.orthogonal (ℤ ∙ δ) ⧸
          M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))) := by
  let P := L.integralForm.orthogonal (ℤ ∙ δ)
  let M_in_P := M.submoduleOf P
  have hfree : Module.IsTorsionFree ℤ (L ⧸ P) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun k x hk hkx ↦ by
      have h0 : L.integralForm δ (k • x) = 0 := hkx δ (Submodule.mem_span_singleton_self δ)
      rw [map_zsmul, smul_eq_mul, mul_eq_zero] at h0
      exact fun z hz ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, h0.resolve_left hk.ne_zero, mul_zero]
  let qmap := Submodule.mapQ M P LinearMap.id hM
  let inclQ := Submodule.mapQ M_in_P M P.subtype (fun _ hx ↦ hx)
  have hinclQ_inj : Function.Injective inclQ :=
    (Submodule.mapQ_injective_iff _ _ P.subtype (fun _ hx ↦ hx)).mpr le_rfl
  have htor_le : Submodule.torsion ℤ (L ⧸ M) ≤ LinearMap.range inclQ := by
    intro x hx
    obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff x).mp hx
    have h0 : qmap x = 0 := (smul_eq_zero.mp (by
      rw [← map_zsmul, ← Submonoid.smul_def, hk, map_zero] : (k : ℤ) • qmap x = 0)).resolve_left
      (nonZeroDivisors.coe_ne_zero k)
    induction x using Submodule.Quotient.induction_on with | H x =>
    exact ⟨Submodule.Quotient.mk ⟨x, (Submodule.Quotient.mk_eq_zero _).mp h0⟩, rfl⟩
  exact (inclQ.torsionEquivOfInjective hinclQ_inj htor_le).symm

/-- For a primitive `δ` in a nondegenerate lattice and any submodule `M` with `δ ∈ M ≤ δ^⊥`,
`#Tor((L.isotropicQuotient δ) / Mbar) = #Tor(L / M)`. -/
theorem natCard_torsion_quotient_isotropicQuotient (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : IsPrimitive δ) (M : Submodule ℤ L) (hδM : δ ∈ M)
    (hM : M ≤ L.integralForm.orthogonal (ℤ ∙ δ)) :
    Nat.card (Submodule.torsion ℤ (L.isotropicQuotient δ ⧸
        (M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))).map (L.isotropicQuotientMap δ))) =
      Nat.card (Submodule.torsion ℤ (L ⧸ M)) := by
  let e1 := L.isotropicQuotientQuotEquiv hδ M hδM
  exact ((Nat.card_congr (L.torsionQuotientOrthogonalEquiv δ M hM).toEquiv).trans
    ((Nat.card_congr (e1.submoduleMap _).toEquiv).trans
      (congrArg (fun S : Submodule ℤ _ ↦ Nat.card S) e1.map_torsion))).symm

end TauCeti.IntegralLattice
