/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import TauCeti.Algebra.Module.Primitive.Rational
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Splitting the orthogonal complement of an isotropic vector

* `TauCeti.IntegralLattice.isCompl_span_pair_orthogonal`,
  `TauCeti.IntegralLattice.coe_projectionOnto_orthogonal_span_pair`,
  `TauCeti.IntegralLattice.isUnimodular_restrict_orthogonal_span_pair`: orthogonal splitting and
  unimodularity for `(ℤv + ℤw)^⊥` when `v² = 0` and `v · w = 1`.
* `TauCeti.IntegralLattice.restrictRadicalQuotientMap_orthogonal_eq_zero_iff`: for a primitive
  vector `v` in a nondegenerate lattice, the kernel of `v^⊥ → (v^⊥).radicalQuotient` is
  `v^⊥ ∩ ℤv`, which is `ℤv` when `v` is isotropic.
* `TauCeti.IntegralLattice.orthogonal_span_pair_le_orthogonal_span_singleton_left`,
  `TauCeti.IntegralLattice.isotropicRadicalQuotientIsometry`, and
  `TauCeti.IntegralLattice.isUnimodular_radicalQuotient_restrict_orthogonal`: identification of
  `(v^⊥).radicalQuotient` with `(ℤv + ℤw)^⊥`, which is unimodular when `L` is unimodular.
-/

public section

open Module TensorProduct Submodule

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

section IsotropicPair

/-- Pairing to one is symmetric in the two lattice vectors. -/
private theorem integralForm_eq_one_symm {v w : L} (h : L.integralForm v w = 1) :
    L.integralForm w v = 1 := (L.isSymm_integralForm.eq w v).trans h

variable {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
include hv hvw

/-- The plane spanned by an isotropic vector and a partner pairing to `1` with it is
complementary to its orthogonal complement. -/
theorem isCompl_span_pair_orthogonal :
    IsCompl (span ℤ {v, w}) (L.integralForm.orthogonal (span ℤ {v, w})) := by
  rw [← Matrix.range_cons_cons_empty v w ![]]
  exact L.isCompl_orthogonal_of_restrict_bijective _ (L.bijective_restrict_span_pair hv hvw)

/-- Explicit formula for the projection onto `(ℤv + ℤw)^⊥` along `ℤv + ℤw` when `v² = 0` and
`v · w = 1`. -/
theorem coe_projectionOnto_orthogonal_span_pair (x : L) :
    ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
        (L.isCompl_span_pair_orthogonal hv hvw).symm x : L) =
      x - L.integralForm v x • w -
        (L.integralForm w x - L.integralNorm w * L.integralForm v x) • v := by
  set p := L.integralForm.orthogonal (span ℤ {v, w})
  set q := span ℤ {v, w}
  set rhs := x - L.integralForm v x • w -
    (L.integralForm w x - L.integralNorm w * L.integralForm v x) • v
  have hwv : L.integralForm w v = 1 := L.integralForm_eq_one_symm hvw
  have hrhs : rhs ∈ p := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mpr
    ⟨by simp [rhs, hv, hvw], by
      simp only [rhs, map_sub, map_zsmul, smul_eq_mul, hwv, ← integralNorm_apply]
      ring⟩
  have hplane : x - rhs = L.integralForm v x • w +
      (L.integralForm w x - L.integralNorm w * L.integralForm v x) • v := by
    dsimp only [rhs]
    abel
  have hdiff : x - rhs ∈ q := by
    rw [hplane]
    exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
  have hsplit : x = rhs + (x - rhs) := by abel
  conv_lhs =>
    rw [hsplit, map_add,
      Submodule.projectionOnto_apply_left (L.isCompl_span_pair_orthogonal hv hvw).symm ⟨rhs, hrhs⟩,
      Submodule.projectionOnto_apply_of_mem_right
        (L.isCompl_span_pair_orthogonal hv hvw).symm hdiff]
  simp

/-- When `L` is unimodular and `v² = 0`, `v · w = 1`, the restriction of `L` to `(ℤv + ℤw)^⊥` is
unimodular. -/
theorem isUnimodular_restrict_orthogonal_span_pair (hL : L.IsUnimodular) :
    (L.restrict (L.integralForm.orthogonal (span ℤ {v, w}))).IsUnimodular := by
  rw [← Matrix.range_cons_cons_empty v w ![]]
  exact L.isUnimodular_restrict_orthogonal_of_bijective _
    (L.bijective_restrict_span_pair hv hvw) hL

end IsotropicPair

/-! ### Radical quotient of `v^⊥` for an isotropic vector -/

section RadicalQuotient

/-- For a primitive vector `v` in a nondegenerate integral lattice `L`, the kernel of the
radical-quotient projection on `v^⊥` is `v^⊥ ∩ ℤv`. If `v` is isotropic, the kernel is `ℤv`. -/
theorem restrictRadicalQuotientMap_orthogonal_eq_zero_iff [L.IsNondegenerate]
    {v : L} (hprim : IsPrimitive v) (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    L.restrictRadicalQuotientMap (L.integralForm.orthogonal (ℤ ∙ v)) x = 0 ↔ (x : L) ∈ ℤ ∙ v := by
  rw [restrictRadicalQuotientMap_eq_zero_iff]
  constructor
  · intro hx
    have hker : LinearMap.ker (L.form (v : V)) ≤ LinearMap.ker (L.form ((x : L) : V)) := by
      intro u hu
      rw [← L.range_restrictMap_orthogonal_span_singleton_eq_ker v, LinearMap.mem_range] at hu
      obtain ⟨z, rfl⟩ := hu
      exact L.form_restrictMap_eq_zero_of_mem_radical hx z
    obtain ⟨q, hq⟩ :=
      Submodule.mem_span_singleton.mp (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
    have hxq : (x : V) = q • (v : V) := sub_eq_zero.mp (L.form_nondegenerate.1 _ fun w ↦ by
      simpa [map_sub, map_smul, sub_eq_zero] using (DFunLike.congr_fun hq w).symm)
    exact hprim.mem_span_singleton_of_coe_eq_smul (M := L.carrier) (x := (x : L)) hxq
  · intro hx
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hx
    rw [one_tmul_mem_radical_restrict_iff]
    intro y
    rw [← hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mp y.property, mul_zero]

/-- The orthogonal complement of `ℤv + ℤw` lies inside the orthogonal complement of `ℤv`. -/
theorem orthogonal_span_pair_le_orthogonal_span_singleton_left (v w : L) :
    L.integralForm.orthogonal (span ℤ {v, w}) ≤ L.integralForm.orthogonal (ℤ ∙ v) :=
  LinearMap.BilinForm.orthogonal_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (subset_span (by simp))))

/-- Projecting off the isotropic plane preserves the class in the radical quotient. -/
private theorem restrictRadicalQuotientMap_projectionOnto_orthogonal_span_pair
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    L.restrictRadicalQuotientMap _ (Submodule.inclusion
        (L.orthogonal_span_pair_le_orthogonal_span_singleton_left v w)
        ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
          (L.isCompl_span_pair_orthogonal hv hvw).symm x)) =
      L.restrictRadicalQuotientMap _ x := by
  have hv_mem : v ∈ L.integralForm.orthogonal (ℤ ∙ v) :=
    LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mpr hv
  have hdiff : Submodule.inclusion (L.orthogonal_span_pair_le_orthogonal_span_singleton_left v w)
      ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
        (L.isCompl_span_pair_orthogonal hv hvw).symm x) - x =
      -(L.integralForm w x) • ⟨v, hv_mem⟩ := Subtype.ext <| by
    have hxv : L.integralForm v x = 0 :=
      LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mp x.property
    simp [L.coe_projectionOnto_orthogonal_span_pair hv hvw, hxv]
  apply sub_eq_zero.mp
  rw [← map_sub, hdiff, restrictRadicalQuotientMap_eq_zero_iff,
    one_tmul_mem_radical_restrict_iff]
  intro y
  simp [LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mp y.property]

/-- Inside `v^⊥`, the complement `(ℤv + ℤw)^⊥` of the plane is a complement of the kernel `ℤv` of
the radical-quotient projection. -/
private theorem isCompl_comap_orthogonal_span_pair_ker [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1) :
    IsCompl ((L.integralForm.orthogonal (span ℤ {v, w})).comap
        (L.integralForm.orthogonal (ℤ ∙ v)).subtype)
      (LinearMap.ker (L.restrictRadicalQuotientMap (L.integralForm.orthogonal (ℤ ∙ v)))) := by
  have hprim : IsPrimitive v :=
    isPrimitive_def.mpr ⟨L.integralForm w, L.integralForm_eq_one_symm hvw⟩
  refine L.isCompl_comap_ker_restrictRadicalQuotientMap
    (LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mpr hv)
    (L.restrictRadicalQuotientMap_orthogonal_eq_zero_iff hprim) _ (L.integralForm w)
    (L.integralForm_eq_one_symm hvw) ?_ ?_
  · intro x hx
    exact LinearMap.mem_ker.mpr (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp hx).2
  · intro x
    rw [LinearMap.BilinForm.mem_orthogonal_span_pair_iff]
    have hx := LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mp x.property
    simp [map_sub, hx, hv, L.isSymm_integralForm.eq w v, hvw]

/-- For an isotropic vector `v` and partner `w` (`v² = 0`, `v · w = 1`) in a nondegenerate
integral lattice, the radical quotient of `v^⊥` is canonically isometric to `(ℤv + ℤw)^⊥`. -/
noncomputable def isotropicRadicalQuotientIsometry [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1) :
    Isometry (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotient
      (L.restrict (L.integralForm.orthogonal (span ℤ {v, w}))) :=
  restrictRadicalQuotientIsometry (L.orthogonal_span_pair_le_orthogonal_span_singleton_left v w)
    (L.isCompl_comap_orthogonal_span_pair_ker hv hvw)

/-- The inverse carrier equivalence of `isotropicRadicalQuotientIsometry` sends a vector in
`(ℤv + ℤw)^⊥` to its class in the radical quotient of `v^⊥`. -/
@[simp]
theorem isotropicRadicalQuotientIsometry_carrierEquiv_symm_apply [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (y : L.integralForm.orthogonal (span ℤ {v, w})) :
    (L.isotropicRadicalQuotientIsometry hv hvw).carrierEquiv.symm (L.restrictCarrierEquiv _ y) =
      L.restrictRadicalQuotientMap _
        (Submodule.inclusion (L.orthogonal_span_pair_le_orthogonal_span_singleton_left v w) y) :=
  restrictRadicalQuotientIsometry_carrierEquiv_symm_apply _ _ y

/-- The carrier equivalence of `isotropicRadicalQuotientIsometry` sends the class of `x ∈ v^⊥` to
its projection onto `(ℤv + ℤw)^⊥`. -/
@[simp]
theorem isotropicRadicalQuotientIsometry_carrierEquiv_apply [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    (L.isotropicRadicalQuotientIsometry hv hvw).carrierEquiv (L.restrictRadicalQuotientMap _ x) =
      L.restrictCarrierEquiv _
        ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
          (L.isCompl_span_pair_orthogonal hv hvw).symm x) := by
  rw [isotropicRadicalQuotientIsometry,
    ← L.restrictRadicalQuotientMap_projectionOnto_orthogonal_span_pair hv hvw x,
    restrictRadicalQuotientIsometry_carrierEquiv_apply]

/-- If `L` is unimodular and `v ∈ L` is primitive and isotropic, then the radical quotient of
`v^⊥` is unimodular. -/
theorem isUnimodular_radicalQuotient_restrict_orthogonal (hL : L.IsUnimodular)
    {v : L} (hv : L.integralForm v v = 0) (hprim : IsPrimitive v) :
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotient.IsUnimodular := by
  have _ : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  obtain ⟨w, hvw⟩ := hL.exists_integralForm_eq_one hprim
  exact (L.isotropicRadicalQuotientIsometry hv hvw).isUnimodular_iff.mpr
    (L.isUnimodular_restrict_orthogonal_span_pair hv hvw hL)

end RadicalQuotient


end TauCeti.IntegralLattice
