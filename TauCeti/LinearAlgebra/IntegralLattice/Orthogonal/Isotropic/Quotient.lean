/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The isotropic quotient `δ^⊥ / ℤδ` of an integral lattice

Given an integral lattice `L` and a vector `δ : L`, the radical quotient of the restriction
`L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))` is an integral lattice `L.isotropicQuotient δ`
with nondegenerate bilinear form. When `L` is nondegenerate and `δ` is nonzero and isotropic
(`L.integralForm δ δ = 0`), `rank (L.isotropicQuotient δ) + 2 = rank L`.
If `L` is unimodular and `δ` is isotropic, then `L.isotropicQuotient δ` is unimodular.
When `L` is nondegenerate and `δ` is primitive and isotropic:

* the kernel of `L.isotropicQuotientMap δ : δ^⊥ → L.isotropicQuotient δ` is `ℤ δ`, so
  `L.isotropicQuotient δ` identifies with `δ^⊥ / ℤδ`;
* for any sublattice `M` with `δ ∈ M ≤ δ^⊥`, the torsion subgroup of `L / M` has the same
  cardinality as the torsion subgroup of `(L.isotropicQuotient δ) / Mbar`, where `Mbar` is the
  image of `M` in `L.isotropicQuotient δ`.

For `S ≤ δ^⊥` with radical `ℤδ ∩ S`, the radical quotient of the restriction to `S`
is isometric to the image of `S` in the isotropic quotient.

## Main declarations

* `radicalQuotientIsometryIsotropicQuotientRestrict` gives this isometry.

* `TauCeti.IntegralLattice.isotropicQuotient`: the radical quotient of `δ^⊥`, which identifies
  with `δ^⊥ / ℤδ` when `L` is nondegenerate and `δ` is primitive and isotropic.
* `TauCeti.IntegralLattice.isotropicQuotientMap`: the canonical projection `δ^⊥ →ₗ[ℤ] E`.
* `TauCeti.IntegralLattice.ker_isotropicQuotientMap`: under nondegeneracy and primitivity, the
  kernel is `δ^⊥ ∩ ℤδ`, which is `ℤδ` when `δ` is isotropic.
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
nondegenerate and `δ` is primitive and isotropic, this identifies with
`δ^⊥ / ℤδ`. -/
noncomputable abbrev isotropicQuotient (L : IntegralLattice V) (δ : L) :
    IntegralLattice ((ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ δ)) ⧸
      (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical) :=
  (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radicalQuotient

/-- The canonical projection `δ^⊥ →ₗ[ℤ] L.isotropicQuotient δ`. -/
noncomputable abbrev isotropicQuotientMap (L : IntegralLattice V) (δ : L) :
    L.integralForm.orthogonal (ℤ ∙ δ) →ₗ[ℤ] L.isotropicQuotient δ :=
  L.restrictRadicalQuotientMap (L.integralForm.orthogonal (ℤ ∙ δ))

@[simp] theorem isotropicQuotientMap_self (L : IntegralLattice V) {δ : L}
    (h0 : L.integralForm δ δ = 0) :
    L.isotropicQuotientMap δ ⟨δ, L.integralForm.self_mem_orthogonal_span_singleton h0⟩ = 0 :=
  (L.restrictRadicalQuotientMap_eq_zero_iff_forall _ _).mpr fun y ↦
    (LinearMap.BilinForm.mem_orthogonal_iff.mp y.property) δ (mem_span_singleton_self δ)

/-- If every vector in `δ^⊥` has even norm in `L`, then `L.isotropicQuotient δ` is even. -/
theorem isEven_isotropicQuotient (L : IntegralLattice V) (δ : L)
    (heven : ∀ x ∈ L.integralForm.orthogonal (ℤ ∙ δ), Even (L.integralNorm x)) :
    (L.isotropicQuotient δ).IsEven :=
  ((L.isEven_restrict_iff (L.integralForm.orthogonal (ℤ ∙ δ))).mpr
    fun x ↦ heven x x.property).radicalQuotient

section Restriction

variable (L : IntegralLattice V) {δ : L}

local notation "P" => L.integralForm.orthogonal (ℤ ∙ δ)
local notation "E" => L.isotropicQuotient δ

/-- Restrict the projection along a vector to a submodule of its orthogonal and its image. -/
noncomputable def restrictIsotropicQuotientMap {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ)) :
    S →ₗ[ℤ] T :=
  (LinearEquiv.ofEq _ _ hT.symm).toLinearMap ∘ₗ
    (L.isotropicQuotientMap δ).submoduleMap (S.comap (P).subtype) ∘ₗ
    (Submodule.comapSubtypeEquivOfLe hSP).symm.toLinearMap

@[simp] theorem restrictIsotropicQuotientMap_apply {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ))
    (x : S) : (L.restrictIsotropicQuotientMap hSP hT x : E) =
      L.isotropicQuotientMap δ (Submodule.inclusion hSP x) := by
  simp [restrictIsotropicQuotientMap, Submodule.inclusion_apply]

/-- The restricted projection is onto the projected sublattice. -/
theorem restrictIsotropicQuotientMap_surjective {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ)) :
    Function.Surjective (L.restrictIsotropicQuotientMap hSP hT) := by
  simpa only [restrictIsotropicQuotientMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] using
    (LinearEquiv.ofEq _ _ hT.symm).surjective.comp
      (((L.isotropicQuotientMap δ).submoduleMap_surjective (S.comap (P).subtype)).comp
        (Submodule.comapSubtypeEquivOfLe hSP).symm.surjective)

/-- If the radical of `S` is its intersection with the isotropic line, projection to the
isotropic quotient has the same kernel as passage to the radical quotient. -/
theorem ker_restrictIsotropicQuotientMap
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ δ).comap S.subtype) :
    LinearMap.ker (L.restrictIsotropicQuotientMap hSP hT) =
      LinearMap.ker (L.restrictRadicalQuotientMap S) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have h : L.restrictIsotropicQuotientMap hSP hT x = 0 ↔
      L.isotropicQuotientMap δ (Submodule.inclusion hSP x) = 0 := by
    rw [Subtype.ext_iff, L.restrictIsotropicQuotientMap_apply, Submodule.coe_zero]
  rw [h, isotropicQuotientMap, L.restrictRadicalQuotientMap_eq_zero_iff_forall]
  constructor
  · intro hx
    exact (L.restrictRadicalQuotientMap_eq_zero_iff_forall S x).mpr
      fun y ↦ hx (Submodule.inclusion hSP y)
  · intro hx y
    have hx' : x ∈ LinearMap.ker (L.restrictRadicalQuotientMap S) := LinearMap.mem_ker.mpr hx
    rw [hker] at hx'
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp y.property) x.val hx'

/-- Identify the radical quotient of a submodule with its projected image when its radical
is the restriction of the line. -/
noncomputable def radicalQuotientIsometryIsotropicQuotientRestrict
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ δ).comap S.subtype) :
    Isometry (L.restrict S).radicalQuotient ((E).restrict T) :=
  Isometry.ofCarrierEquiv
    ((LinearMap.equivOfSurjectiveOfKerEq _ _ (L.restrictRadicalQuotientMap_surjective S)
      (L.restrictIsotropicQuotientMap_surjective hSP hT)
      (L.ker_restrictIsotropicQuotientMap hSP hT hker).symm).trans ((E).restrictCarrierEquiv T))
    fun a b ↦ by
      obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective S a
      obtain ⟨y, rfl⟩ := L.restrictRadicalQuotientMap_surjective S b
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearMap.equivOfSurjectiveOfKerEq_apply, LinearMap.equivOfSurjectiveOfKerEq_apply,
        integralForm_restrictCarrierEquiv, restrictIsotropicQuotientMap_apply,
        restrictIsotropicQuotientMap_apply]
      exact (L.integralForm_restrictRadicalQuotientMap P _ _).trans
        (L.integralForm_restrictRadicalQuotientMap S x y).symm

/-- On classes of elements of `S`, the isometry is induced by the isotropic projection. -/
@[simp] theorem radicalQuotientIsometryIsotropicQuotientRestrict_apply
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap δ))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ δ).comap S.subtype) (x : S) :
    (((E).restrictCarrierEquiv T).symm
      ((L.radicalQuotientIsometryIsotropicQuotientRestrict hSP hT hker).carrierEquiv
        (L.restrictRadicalQuotientMap S x)) : E) =
      L.isotropicQuotientMap δ (Submodule.inclusion hSP x) := by
  unfold radicalQuotientIsometryIsotropicQuotientRestrict
  rw [Isometry.carrierEquiv_ofCarrierEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.equivOfSurjectiveOfKerEq_apply, restrictIsotropicQuotientMap_apply]

end Restriction

/-- When `L` is nondegenerate and `δ` is primitive, the kernel of `isotropicQuotientMap` is
`δ^⊥ ∩ ℤδ`, viewed as a submodule of `δ^⊥`. For isotropic `δ`, this is the whole line `ℤδ`. -/
theorem ker_isotropicQuotientMap (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : IsPrimitive δ) :
    LinearMap.ker (L.isotropicQuotientMap δ) =
      (ℤ ∙ δ).comap (L.integralForm.orthogonal (ℤ ∙ δ)).subtype := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  rw [isotropicQuotientMap, L.restrictRadicalQuotientMap_eq_zero_iff_forall]
  constructor
  · intro hrad
    have hx_orth : x ∈ L.integralForm.orthogonal (L.integralForm.orthogonal (ℤ ∙ δ)) :=
      fun z hz ↦ (L.isSymm_integralForm.eq z x).trans (hrad ⟨z, hz⟩)
    obtain ⟨k, hk, hkx⟩ := (L.mem_orthogonal_orthogonal_iff (ℤ ∙ δ) x).mp hx_orth
    exact hδ.mem_span_singleton_of_zsmul_mem hk hkx
  · intro hxd y
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hxd
    have hy := (LinearMap.BilinForm.mem_orthogonal_iff.mp y.property) δ (mem_span_singleton_self δ)
    rw [Subtype.coe_mk, ← hk, map_zsmul, LinearMap.smul_apply,
      hy, smul_zero]

/-- In a nondegenerate lattice, a vector of `δ^⊥` maps to zero in `L.isotropicQuotient δ` if and
only if it is an integer multiple of primitive `δ`. -/
theorem isotropicQuotientMap_eq_zero_iff (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : IsPrimitive δ) (x : L.integralForm.orthogonal (ℤ ∙ δ)) :
    L.isotropicQuotientMap δ x = 0 ↔ (x : L) ∈ ℤ ∙ δ := by
  simpa only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype] using
    SetLike.ext_iff.mp (L.ker_isotropicQuotientMap hδ) x

private theorem range_restrictMap_orthogonal_span_singleton (L : IntegralLattice V) (δ : L) :
    LinearMap.range (L.restrictMap (L.integralForm.orthogonal (ℤ ∙ δ))) =
      L.form.orthogonal (ℚ ∙ (δ : V)) := by
  rw [L.range_restrictMap_orthogonal, L.range_restrictMap, Submodule.map_span,
    Set.image_singleton, Submodule.subtype_apply, Submodule.span_span_of_tower]

/-- The restricted form on the orthogonal hyperplane has radical the given isotropic line. -/
theorem map_restrictMap_radical_orthogonal_span_singleton (L : IntegralLattice V)
    [L.IsNondegenerate] {δ : L} (h0 : L.integralForm δ δ = 0) :
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radical.map (L.restrictMap _) =
      ℚ ∙ (δ : V) := by
  have := L.finiteDimensional
  let S := L.integralForm.orthogonal (ℤ ∙ δ)
  let f := L.restrictMap S
  have hrange : LinearMap.range f = L.form.orthogonal (ℚ ∙ (δ : V)) :=
    L.range_restrictMap_orthogonal_span_singleton δ
  have horth : L.form.orthogonal (LinearMap.range f) = (ℚ ∙ (δ : V)) := by
    rw [hrange, L.form.orthogonal_orthogonal L.form_nondegenerate L.isSymm.isRefl]
  ext v
  rw [← horth, Submodule.mem_map, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨y, rfl⟩
    rw [L.isSymm.eq, L.form_restrictMap]
    exact ((L.restrict S).mem_radical_iff x).mp hx y
  · intro hv
    have hvD : v ∈ (ℚ ∙ (δ : V)) := by
      rwa [← horth, LinearMap.BilinForm.mem_orthogonal_iff]
    have hle : (ℚ ∙ (δ : V)) ≤ LinearMap.range f := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨1 ⊗ₜ[ℤ] ⟨δ, L.integralForm.self_mem_orthogonal_span_singleton h0⟩, by simp [f]⟩
    obtain ⟨x, rfl⟩ := hle hvD
    exact ⟨x, ((L.restrict S).mem_radical_iff x).mpr fun y ↦ by
      rw [← L.form_restrictMap, L.isSymm.eq]
      exact hv _ ⟨y, rfl⟩, rfl⟩

/-- When `L` is nondegenerate and `δ` is nonzero and isotropic,
`rank (L.isotropicQuotient δ) + 2 = rank L`. -/
theorem finrank_isotropicQuotient_add_two (L : IntegralLattice V) [L.IsNondegenerate] {δ : L}
    (hδ : δ ≠ 0) (h0 : L.integralForm δ δ = 0) :
    Module.finrank ℤ (L.isotropicQuotient δ) + 2 = Module.finrank ℤ L := by
  have := L.finiteDimensional
  let S := L.integralForm.orthogonal (ℤ ∙ δ)
  let f := L.restrictMap S
  let D := ℚ ∙ (δ : V)
  have hrange : LinearMap.range f = L.form.orthogonal D :=
    L.range_restrictMap_orthogonal_span_singleton δ
  have hline : Module.finrank ℚ D = 1 :=
    finrank_span_singleton (fun h ↦ hδ (Subtype.ext h))
  have hperp := L.form.finrank_orthogonal L.form_nondegenerate D
  rw [← hrange, LinearMap.finrank_range_of_inj (L.restrictMap_injective S), hline] at hperp
  have hrad := L.map_restrictMap_radical_orthogonal_span_singleton h0
  have hrank := ((L.restrict S).radical.equivMapOfInjective f
    (L.restrictMap_injective S)).finrank_eq
  rw [hrad, hline] at hrank
  have hquot := (L.restrict S).radical.finrank_quotient_add_finrank
  rw [← (L.isotropicQuotient δ).finrank_carrier, hrank] at hquot
  rw [L.finrank_carrier]
  omega

private theorem sub_smul_mem_orthogonal_pair (L : IntegralLattice V) {δ e : L}
    (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1)
    {x : L} (hx : x ∈ L.integralForm.orthogonal (ℤ ∙ δ)) :
    x - L.integralForm e x • δ ∈ L.integralForm.orthogonal (span ℤ (Set.range ![δ, e])) := by
  rw [LinearMap.BilinForm.mem_orthogonal_span_range_iff, Fin.forall_fin_two]
  have hxδ := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) δ (mem_span_singleton_self δ)
  exact ⟨by simp [hxδ, h0],
    by simp [L.isSymm_integralForm.eq e δ, he]⟩

private theorem injective_isotropicQuotientMap_perp (L : IntegralLattice V) [L.IsNondegenerate]
    {δ e : L} (he : L.integralForm δ e = 1) :
    Function.Injective
      ((L.isotropicQuotientMap δ).comp
        (Submodule.inclusion
          (L.integralForm.orthogonal_span_range_le_orthogonal_span_singleton ![δ, e] 0))) := by
  refine (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun ⟨x, hxP⟩ hfx ↦ ?_)
  have hxδ : x ∈ L.integralForm.orthogonal (ℤ ∙ δ) :=
    L.integralForm.orthogonal_span_range_le_orthogonal_span_singleton ![δ, e] 0 hxP
  have hrad := (L.restrictRadicalQuotientMap_eq_zero_iff_forall (L.integralForm.orthogonal (ℤ ∙ δ))
    ⟨x, hxδ⟩).mp hfx
  have hx_pair : L.integralForm x e = 0 := (L.isSymm_integralForm.eq _ _).trans
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hxP) _ (subset_span ⟨1, rfl⟩))
  exact Subtype.ext <| ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1 x fun y ↦
    have hy' : y - L.integralForm δ y • e ∈ L.integralForm.orthogonal (ℤ ∙ δ) := by
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro z hz
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp [he]
    by simpa [hx_pair] using hrad ⟨_, hy'⟩

/-- In a nondegenerate lattice, an isotropic vector `δ` and a partner `e` with `δ · e = 1`
give a linear equivalence
`⟨δ, e⟩^⊥ ≃ₗ[ℤ] L.isotropicQuotient δ`. -/
noncomputable def orthogonalSpanPairEquivIsotropicQuotient (L : IntegralLattice V)
    [L.IsNondegenerate]
    {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    L.integralForm.orthogonal (span ℤ (Set.range ![δ, e])) ≃ₗ[ℤ] L.isotropicQuotient δ :=
  LinearEquiv.ofBijective
    ((L.isotropicQuotientMap δ).comp
      (Submodule.inclusion
        (L.integralForm.orthogonal_span_range_le_orthogonal_span_singleton ![δ, e] 0)))
    ⟨L.injective_isotropicQuotientMap_perp he, fun q ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := L.restrictRadicalQuotientMap_surjective _ q
      refine ⟨⟨_, L.sub_smul_mem_orthogonal_pair h0 he hx⟩, ?_⟩
      rw [LinearMap.comp_apply]
      -- Express the included vector as a difference in the submodule so map_sub applies.
      change L.isotropicQuotientMap δ (⟨x, hx⟩ - L.integralForm e x •
        ⟨δ, L.integralForm.self_mem_orthogonal_span_singleton h0⟩) =
          L.isotropicQuotientMap δ ⟨x, hx⟩
      simp only [map_sub, map_zsmul, L.isotropicQuotientMap_self h0, smul_zero, sub_zero]⟩

/-- The equivalence on `⟨δ, e⟩^⊥` applies the quotient map to the included vector. -/
@[simp]
theorem orthogonalSpanPairEquivIsotropicQuotient_apply (L : IntegralLattice V) [L.IsNondegenerate]
    {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1)
    (x : L.integralForm.orthogonal (span ℤ (Set.range ![δ, e]))) :
    L.orthogonalSpanPairEquivIsotropicQuotient h0 he x =
      L.isotropicQuotientMap δ
        ⟨x, L.integralForm.orthogonal_span_range_le_orthogonal_span_singleton ![δ, e] 0
          x.property⟩ := by
  unfold orthogonalSpanPairEquivIsotropicQuotient
  refine (LinearEquiv.ofBijective_apply _ x).trans ?_
  exact congrArg (L.isotropicQuotientMap δ) (Subtype.ext (Submodule.coe_inclusion _ _))

/-- In a nondegenerate lattice, an isotropic vector `δ` and a partner `e` with `δ · e = 1`
give an isometry from the rationalized restriction of `⟨δ, e⟩^⊥` onto `L.isotropicQuotient δ`. -/
noncomputable def orthogonalSpanPairIsometryIsotropicQuotient (L : IntegralLattice V)
    [L.IsNondegenerate]
    {δ e : L} (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1) :
    Isometry
      (ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal
        (span ℤ (Set.range ![δ, e])))) (L.isSymm_integralForm.restrict _))
      (L.isotropicQuotient δ) := by
  refine Isometry.ofCarrierEquiv
    ((ofIntegralForm.carrierEquiv _ _).symm.trans
      (L.orthogonalSpanPairEquivIsotropicQuotient h0 he))
    fun x y ↦ ?_
  obtain ⟨x', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective x
  obtain ⟨y', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective y
  rw [ofIntegralForm.integralForm_carrierEquiv, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    orthogonalSpanPairEquivIsotropicQuotient_apply, integralForm_restrictRadicalQuotientMap]

/-- On the lattice carrier, the isometry identifies the rationalized restriction with
`⟨δ, e⟩^⊥` and then applies the quotient equivalence. -/
@[simp] theorem carrierEquiv_orthogonalSpanPairIsometryIsotropicQuotient (L : IntegralLattice V)
    [L.IsNondegenerate] {δ e : L} (h0 : L.integralForm δ δ = 0)
    (he : L.integralForm δ e = 1) :
    (L.orthogonalSpanPairIsometryIsotropicQuotient h0 he).carrierEquiv =
      (ofIntegralForm.carrierEquiv _ _).symm.trans
        (L.orthogonalSpanPairEquivIsotropicQuotient h0 he) := by
  rw [orthogonalSpanPairIsometryIsotropicQuotient, Isometry.carrierEquiv_ofCarrierEquiv]

private theorem isUnimodular_isotropicQuotient_zero (L : IntegralLattice V) (hL : L.IsUnimodular) :
    (L.isotropicQuotient 0).IsUnimodular := by
  have htop : L.integralForm.orthogonal (ℤ ∙ (0 : L)) = ⊤ := by simp
  let e := LinearEquiv.ofTop _ htop
  have hinj : Function.Injective (L.isotropicQuotientMap 0) := by
    rw [← LinearMap.ker_eq_bot]
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    apply Subtype.ext
    refine ((nondegenerate_integralForm_iff L).mpr hL.nondegenerate).1 x fun y ↦ ?_
    exact (L.restrictRadicalQuotientMap_eq_zero_iff_forall _ x).mp hx
      ⟨y, htop.symm ▸ Submodule.mem_top⟩
  have hf : Function.Bijective (L.isotropicQuotientMap 0) :=
    ⟨hinj, L.restrictRadicalQuotientMap_surjective _⟩
  let f := LinearEquiv.ofBijective (L.isotropicQuotientMap 0) hf
  let g : Isometry L (L.isotropicQuotient 0) := Isometry.ofCarrierEquiv (e.symm.trans f) (by
    intro x y
    dsimp only [f, LinearEquiv.trans_apply]
    rw [LinearEquiv.ofBijective_apply _ (hf := hf) (e.symm x),
      LinearEquiv.ofBijective_apply _ (hf := hf) (e.symm y),
      L.integralForm_restrictRadicalQuotientMap]
    simp [e])
  exact g.isUnimodular_iff.mp hL

/-- In a unimodular lattice, the radical quotient of the orthogonal complement of any isotropic
vector is unimodular. -/
theorem isUnimodular_isotropicQuotient (L : IntegralLattice V) (hL : L.IsUnimodular)
    {δ : L} (h0 : L.integralForm δ δ = 0) :
    (L.isotropicQuotient δ).IsUnimodular := by
  by_cases hδ : δ = 0
  · subst δ
    exact L.isUnimodular_isotropicQuotient_zero hL
  obtain ⟨p, hp, hp0, hperp⟩ := L.exists_isPrimitive_isotropic_orthogonal_eq hδ h0
  -- The radical quotient depends only on the orthogonal submodule.
  rw [isotropicQuotient, hperp]
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one hp
  have hsplit := L.orthogonalSplittingIsometry (span ℤ (Set.range ![p, e]))
    (L.bijective_restrict_span_pair hp0 he)
  exact (L.orthogonalSpanPairIsometryIsotropicQuotient hp0 he).isUnimodular_iff.mp
    ((isUnimodular_orthogonalSum_iff _ _).mp (hsplit.isUnimodular_iff.mpr hL)).2

/-- For a primitive `δ` in a nondegenerate lattice and any submodule `M` with `δ ∈ M`,
`δ^⊥ / (M ∩ δ^⊥)` is linearly equivalent to `(L.isotropicQuotient δ) / Mbar`. -/
noncomputable def isotropicQuotientQuotEquiv (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : IsPrimitive δ) (M : Submodule ℤ L) (hδM : δ ∈ M) :
    (L.integralForm.orthogonal (ℤ ∙ δ) ⧸ M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))) ≃ₗ[ℤ]
      (L.isotropicQuotient δ ⧸
        (M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))).map (L.isotropicQuotientMap δ)) :=
  let P := L.integralForm.orthogonal (ℤ ∙ δ)
  let M_in_P := M.submoduleOf P
  let Mbar := M_in_P.map (L.isotropicQuotientMap δ)
  have hker_le : LinearMap.ker (L.isotropicQuotientMap δ) ≤ M_in_P := by
    rw [L.ker_isotropicQuotientMap hδ]
    exact Submodule.comap_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hδM))
  (Submodule.quotEquivOfEq _ _ (Submodule.comap_map_eq_self hker_le).symm).trans
    (LinearMap.quotientComapEquivOfSupEqTop (L.isotropicQuotientMap δ) Mbar (by
      rw [LinearMap.range_eq_top.mpr (L.restrictRadicalQuotientMap_surjective _), top_sup_eq]))

/-- The equivalence on the further quotient sends a class to the class of its image under
`isotropicQuotientMap`. -/
@[simp] theorem isotropicQuotientQuotEquiv_mk (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : IsPrimitive δ) (M : Submodule ℤ L) (hδM : δ ∈ M)
    (x : L.integralForm.orthogonal (ℤ ∙ δ)) :
    L.isotropicQuotientQuotEquiv hδ M hδM (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (L.isotropicQuotientMap δ x) := by
  simp only [isotropicQuotientQuotEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk]

/-- For a primitive `δ` in a nondegenerate lattice and any submodule `M` with `δ ∈ M ≤ δ^⊥`,
`#Tor((L.isotropicQuotient δ) / Mbar) = #Tor(L / M)`. -/
theorem natCard_torsion_quotient_isotropicQuotient (L : IntegralLattice V) [L.IsNondegenerate]
    {δ : L} (hδ : IsPrimitive δ) (M : Submodule ℤ L) (hδM : δ ∈ M)
    (hM : M ≤ L.integralForm.orthogonal (ℤ ∙ δ)) :
    Nat.card (Submodule.torsion ℤ (L.isotropicQuotient δ ⧸
        (M.submoduleOf (L.integralForm.orthogonal (ℤ ∙ δ))).map (L.isotropicQuotientMap δ))) =
      Nat.card (Submodule.torsion ℤ (L ⧸ M)) := by
  let e1 := L.isotropicQuotientQuotEquiv hδ M hδM
  let e := (L.integralForm.orthogonal (ℤ ∙ δ)).torsionQuotientEquivOfIsTorsionFree M hM
  exact ((Nat.card_congr e.toEquiv).trans
    ((Nat.card_congr (e1.submoduleMap _).toEquiv).trans
      (congrArg (fun S : Submodule ℤ _ ↦ Nat.card S) e1.map_torsion))).symm

/-- The isotropic quotient of an even integral lattice is even. -/
theorem isEven_isotropicQuotient_of_isEven {L : IntegralLattice V} (hL : L.IsEven) (δ : L) :
    (L.isotropicQuotient δ).IsEven :=
  (hL.restrict (L.integralForm.orthogonal (ℤ ∙ δ))).radicalQuotient

/-- If `δ` is a characteristic vector of `L`, then every vector orthogonal to `δ` has even norm,
so `L.isotropicQuotient δ` is even. -/
theorem isEven_isotropicQuotient_of_isCharacteristicVector {L : IntegralLattice V} {δ : L}
    (hδ : L.IsCharacteristicVector δ) : (L.isotropicQuotient δ).IsEven := by
  refine L.isEven_isotropicQuotient δ fun x hx ↦ ?_
  have h0 : L.integralForm δ x = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) δ (mem_span_singleton_self δ)
  have hmod : L.integralForm δ x ≡ L.integralNorm x [ZMOD 2] :=
    (L.isCharacteristicVector_iff δ).mp hδ x
  rw [h0] at hmod
  exact even_iff_two_dvd.mpr (by simpa only [Int.modEq_iff_dvd, sub_zero] using hmod)

end TauCeti.IntegralLattice
