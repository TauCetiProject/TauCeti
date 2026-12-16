/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.UnitNorm
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Splitting a unimodular lattice at an isotropic vector

Let `L` be a unimodular integral lattice whose rational form is isotropic. Clearing denominators
and dividing by the content gives a primitive isotropic vector `v ∈ L`, and unimodularity gives a
partner `w ∈ L` with `B(v, w) = 1`. The plane spanned by `v` and `w` has Gram matrix
`!![0, 1; 1, B(w, w)]` of determinant `-1`, so it splits off orthogonally. From this:

* if `L` is even, `w` can be corrected to an isotropic vector, the plane is the hyperbolic plane
  `U`, and `L ≅ U ⊕ Y` with `Y` even and unimodular;
* if `L` is odd, then for either sign `ε = ±1` there are orthogonal vectors `u, y ∈ L` with
  `u² = ε` and `y² = -ε`, so `L ≅ ⟨ε⟩ ⊕ Y` with `Y` unimodular and containing a vector of norm
  `-ε`; in particular `Y` is odd again.

These are the integral steps of the classification of indefinite unimodular lattices: the
isotropic vector itself comes from the Hasse–Minkowski theorem, which is not used here. Neither
nondegeneracy beyond unimodularity nor any definiteness is assumed.

## Main results

* `TauCeti.IntegralLattice.exists_isPrimitive_integralNorm_eq_zero`: an isotropic rational form
  has a primitive isotropic lattice vector.
* `TauCeti.IntegralLattice.hyperbolicPlaneSplittingIsometry`: a hyperbolic pair `v, w` splits
  off a copy of `U`, with its orthogonal complement as the second summand.
* `TauCeti.IntegralLattice.IsUnimodular.exists_isometry_hyperbolicPlane_orthogonalSum`: an
  even unimodular lattice with isotropic rational form is `U ⊕ Y` with `Y` even unimodular.
* `TauCeti.IntegralLattice.IsUnimodular.exists_isometry_rankOne_orthogonalSum`: an odd
  unimodular lattice with isotropic rational form is `⟨ε⟩ ⊕ Y`, for either `ε = ±1`, with `Y`
  unimodular and representing `-ε`.
* `TauCeti.IntegralLattice.isCompl_span_pair_orthogonal`,
  `TauCeti.IntegralLattice.coe_projectionOnto_orthogonal_span_pair`,
  `TauCeti.IntegralLattice.isUnimodular_restrict_orthogonal_span_pair`: orthogonal splitting and
  unimodularity for `(ℤv + ℤw)^⊥` when `v² = 0` and `v · w = 1`.
* `TauCeti.IntegralLattice.radicalQuotientMap_restrict_orthogonal_eq_zero_iff`: for a primitive
  vector `v` in a nondegenerate lattice, the kernel of `v^⊥ → (v^⊥).radicalQuotient` is
  `v^⊥ ∩ ℤv`, which is `ℤv` when `v` is isotropic.
* `TauCeti.IntegralLattice.orthogonal_span_pair_le_singleton`,
  `TauCeti.IntegralLattice.isotropicRadicalQuotientIsometry`, and
  `TauCeti.IntegralLattice.isUnimodular_radicalQuotient_restrict_orthogonal`: identification of
  `(v^⊥).radicalQuotient` with `(ℤv + ℤw)^⊥`, which is unimodular when `L` is unimodular.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §2.2.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II.
-/

public section

open Module TensorProduct Submodule

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ### Primitive isotropic vectors -/

variable (L : IntegralLattice V)

/-- If the rational form of `L` is isotropic, then `L` contains a primitive isotropic vector. -/
theorem exists_isPrimitive_integralNorm_eq_zero (hiso : ¬ L.norm.Anisotropic) :
    ∃ v : L, IsPrimitive v ∧ L.integralNorm v = 0 := by
  obtain ⟨x, hx, hx₀⟩ : ∃ x : V, L.norm x = 0 ∧ x ≠ 0 := by
    simpa [QuadraticMap.Anisotropic] using hiso
  -- Clear the denominators of `x`, then divide by the content.
  obtain ⟨s, hs, hsx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top x
  have hsx' : ((⟨s • x, hsx⟩ : L) : V) = (s : ℚ) • x := (Int.cast_smul_eq_zsmul ℚ s x).symm
  have hne : (⟨s • x, hsx⟩ : L) ≠ 0 := by
    intro h
    have h' := congrArg ((↑) : L → V) h
    rw [hsx', ZeroMemClass.coe_zero, smul_eq_zero] at h'
    exact h'.elim (Int.cast_ne_zero.mpr hs) hx₀
  obtain ⟨d, v, hd, hv, hdv⟩ := exists_eq_zsmul_isPrimitive hne
  refine ⟨v, hv, ?_⟩
  apply Int.cast_injective (α := ℚ)
  have hcoe : (s : ℚ) • x = (d : ℚ) • (v : V) := by
    rw [← hsx', hdv, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have hnorm : L.norm ((d : ℚ) • (v : V)) = 0 := by
    rw [← hcoe, QuadraticMap.map_smul, hx, smul_zero]
  simpa [integralNorm_apply, integralForm_cast, ← norm_apply, hd.ne'] using hnorm

/-! ### The plane of an isotropic vector and a partner -/

private theorem span_range_pair_eq (v w : L) :
    span ℤ (Set.range ![v, w]) = span ℤ {v, w} := by
  congr 1; ext x; simp [or_comm]

section IsotropicPair

variable {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
include hv hvw

/-- The Gram matrix of `v, w` is `!![0, 1; 1, w²]`, of determinant `-1`. -/
private theorem integralForm_pair (i j : Fin 2) :
    L.integralForm (![v, w] i) (![v, w] j) = 1 * !![0, 1; 1, L.integralForm w w] i j := by
  have hwv : L.integralForm w v = 1 := by rw [L.isSymm_integralForm.eq w v]; exact hvw
  fin_cases i <;> fin_cases j <;> simp [hv, hvw, hwv]

omit hv hvw in
private theorem isUnit_det_pair : IsUnit !![(0 : ℤ), 1; 1, L.integralForm w w].det := by
  simp [Matrix.det_fin_two_of]

/-- An isotropic vector and a partner pairing to `1` with it are linearly independent. -/
private theorem linearIndependent_pair : LinearIndependent ℤ ![v, w] :=
  LinearMap.BilinForm.linearIndependent_of_isUnit_det (one_mem _) (L.integralForm_pair hv hvw)
    L.isUnit_det_pair

/-- The integral form restricted to the plane spanned by an isotropic vector and a partner is
bijective onto the dual, since its Gram matrix is invertible over `ℤ`. -/
theorem bijective_restrict_span_pair :
    Function.Bijective (L.integralForm.restrict (span ℤ (Set.range ![v, w]))) :=
  (LinearMap.BilinForm.isModular_one_iff.mp (LinearMap.BilinForm.isModular_restrict_span_range
    (one_mem _) (L.integralForm_pair hv hvw) L.isUnit_det_pair)).bijective_left

/-- The plane spanned by an isotropic vector and a partner pairing to `1` with it is
complementary to its orthogonal complement. -/
theorem isCompl_span_pair_orthogonal :
    IsCompl (span ℤ {v, w}) (L.integralForm.orthogonal (span ℤ {v, w})) := by
  rw [← L.span_range_pair_eq v w]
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
  have hwv : L.integralForm w v = 1 := (L.isSymm_integralForm.eq w v).trans hvw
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
  let e := L.orthogonalSplittingIsometry (span ℤ (Set.range ![v, w]))
    (L.bijective_restrict_span_pair hv hvw)
  have hunim := ((isUnimodular_orthogonalSum_iff _ _).mp (e.isUnimodular_iff.mpr hL)).2
  have hres : ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal (span ℤ {v, w})))
      (L.isSymm_integralForm.restrict _) =
      L.restrict (L.integralForm.orthogonal (span ℤ {v, w})) :=
    IntegralLattice.ext (by rw [restrict_carrier, ofIntegralForm_carrier])
      (by rw [restrict_form, ofIntegralForm_form])
  rw [L.span_range_pair_eq v w] at hunim
  exact hres ▸ hunim

end IsotropicPair

/-! ### Radical quotient of `v^⊥` for an isotropic vector -/

section RadicalQuotient

private theorem mem_orthogonal_singleton_iff {L : IntegralLattice V} {v x : L} :
    x ∈ L.integralForm.orthogonal (ℤ ∙ v) ↔ L.integralForm v x = 0 := by
  rw [LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_span_singleton, LinearMap.mem_ker]

private theorem range_restrictMap_orthogonal_singleton (v : L) :
    LinearMap.range (L.restrictMap (L.integralForm.orthogonal (ℤ ∙ v))) =
      LinearMap.ker (L.form (v : V)) := by
  ext u
  rw [L.range_restrictMap, LinearMap.mem_ker]
  constructor
  · intro hu
    refine Submodule.span_induction (p := fun y _ ↦ L.form (v : V) y = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun q a _ ha ↦ by rw [map_smul, smul_eq_mul, ha, mul_zero]) hu
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff] at hy
    rw [Submodule.coe_subtype, ← L.integralForm_cast, hy, Int.cast_zero]
  · intro hu
    obtain ⟨s, hs, hsu⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
      Submodule.IsFullLattice.span_eq_top u
    have hmem : ⟨s • u, hsu⟩ ∈ L.integralForm.orthogonal (ℤ ∙ v) := by
      rw [mem_orthogonal_singleton_iff]
      apply Int.cast_injective (α := ℚ)
      rw [L.integralForm_cast]
      -- Expose the ambient vector of the lattice subtype to rewrite its integer scalar action.
      change L.form (v : V) (s • u) = (0 : ℤ)
      rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul, hu, mul_zero, Int.cast_zero]
    have hu_smul : (s : ℚ)⁻¹ • (s • u : V) = u := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hs),
        one_smul]
    rw [← hu_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s • u, hsu⟩, hmem, rfl⟩)

private theorem restrictCarrierEquiv_mem_radical_orthogonal_singleton
    {v u : L} (hu : u ∈ L.integralForm.orthogonal (ℤ ∙ v)) (huv : ∃ k : ℤ, k • v = u) :
    ((L.restrictCarrierEquiv (L.integralForm.orthogonal (ℤ ∙ v)) ⟨u, hu⟩ :
        L.restrict (L.integralForm.orthogonal (ℤ ∙ v))) :
        ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ v)) ∈
      (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radical := by
  obtain ⟨k, hk⟩ := huv
  rw [mem_radical_iff]
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul q s =>
    have hvs : L.integralForm v s = 0 := mem_orthogonal_singleton_iff.mp s.property
    rw [coe_restrictCarrierEquiv_apply, ← L.form_restrictMap, restrictMap_tmul,
      restrictMap_tmul, one_smul, map_smul]
    -- Expose the ambient coercions of the two subtype constructors for the form evaluation.
    change q • L.form ((u : L) : V) ((s : L) : V) = 0
    rw [← hk, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ,
      map_smul, LinearMap.smul_apply, ← L.integralForm_cast, hvs]
    simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- For a primitive vector `v` in a nondegenerate integral lattice `L`, the kernel of the
radical-quotient map on `v^⊥` is `v^⊥ ∩ ℤv`. If `v` is isotropic, the kernel is `ℤv`. -/
theorem radicalQuotientMap_restrict_orthogonal_eq_zero_iff [L.IsNondegenerate]
    {v : L} (hprim : IsPrimitive v) (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotientMap
        (L.restrictCarrierEquiv _ x) = 0 ↔ (x : L) ∈ ℤ ∙ v := by
  rw [radicalQuotientMap_eq_zero_iff]
  constructor
  · intro hx
    have hker : LinearMap.ker (L.form (v : V)) ≤ LinearMap.ker (L.form ((x : L) : V)) := by
      intro u hu
      rw [← L.range_restrictMap_orthogonal_singleton v, LinearMap.mem_range] at hu
      obtain ⟨z, rfl⟩ := hu
      rw [LinearMap.mem_ker, ← one_smul ℚ ((x : L) : V), ← L.restrictMap_tmul _ 1 x,
        L.form_restrictMap, ← L.coe_restrictCarrierEquiv_apply,
        ((L.restrict _).mem_radical_iff _).mp hx z]
    obtain ⟨q, hq⟩ :=
      Submodule.mem_span_singleton.mp (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
    have hxq : (x : V) = q • (v : V) := sub_eq_zero.mp (L.form_nondegenerate.1 _ fun w ↦ by
      simpa [map_sub, map_smul, sub_eq_zero] using (DFunLike.congr_fun hq w).symm)
    have hclear : (q.den : ℤ) • (x : L) = q.num • v := Subtype.ext <| by
      rw [Submodule.coe_smul, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, hxq, smul_smul]
      congr 1
      rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
    obtain ⟨f, hf⟩ := isPrimitive_def.mp hprim
    have hnum : q.num = (q.den : ℤ) * f x := by
      have hf' := congrArg f hclear
      simpa only [map_zsmul, smul_eq_mul, hf, mul_one] using hf'.symm
    rw [hnum, mul_smul] at hclear
    refine mem_span_singleton.mpr ⟨f x, Subtype.ext ?_⟩
    have hV : ((q.den : ℤ) : ℚ) • ((x : L) : V) = ((q.den : ℤ) : ℚ) • ((f x • v : L) : V) := by
      simpa only [Submodule.coe_smul, Int.cast_smul_eq_zsmul] using congrArg Subtype.val hclear
    exact (smul_right_injective V
      (Int.cast_ne_zero.mpr (by exact_mod_cast q.pos.ne')) hV).symm
  · intro hx
    exact L.restrictCarrierEquiv_mem_radical_orthogonal_singleton x.property
      (mem_span_singleton.mp hx)

/-- The orthogonal complement of `ℤv + ℤw` lies inside the orthogonal complement of `ℤv`. -/
theorem orthogonal_span_pair_le_singleton (v w : L) :
    L.integralForm.orthogonal (span ℤ {v, w}) ≤ L.integralForm.orthogonal (ℤ ∙ v) :=
  LinearMap.BilinForm.orthogonal_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (subset_span (by simp))))

private theorem radicalQuotientMap_projectionOnto_orthogonal_span_pair
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotientMap
        (L.restrictCarrierEquiv _ (Submodule.inclusion (L.orthogonal_span_pair_le_singleton v w)
          ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
            (L.isCompl_span_pair_orthogonal hv hvw).symm x))) =
      (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotientMap
        (L.restrictCarrierEquiv _ x) := by
  have hv_mem : v ∈ L.integralForm.orthogonal (ℤ ∙ v) := mem_orthogonal_singleton_iff.mpr hv
  have hv_rad := L.restrictCarrierEquiv_mem_radical_orthogonal_singleton hv_mem ⟨1, one_smul ℤ v⟩
  have hdiff : Submodule.inclusion (L.orthogonal_span_pair_le_singleton v w)
      ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
        (L.isCompl_span_pair_orthogonal hv hvw).symm x) - x =
      -(L.integralForm w x) • ⟨v, hv_mem⟩ := Subtype.ext <| by
    have hxv : L.integralForm v x = 0 := mem_orthogonal_singleton_iff.mp x.property
    simp [L.coe_projectionOnto_orthogonal_span_pair hv hvw, hxv]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub (L.restrictCarrierEquiv _), hdiff, map_zsmul,
    (L.restrict _).radicalQuotientMap_eq_zero_iff]
  exact smul_mem _ _ hv_rad

private theorem isometry_radicalQuotient_restrict_orthogonal_aux [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1) :
    let vOrth := L.integralForm.orthogonal (ℤ ∙ v)
    let vwOrth := L.integralForm.orthogonal (span ℤ {v, w})
    let f : L.restrict vwOrth →ₗ[ℤ] (L.restrict vOrth).radicalQuotient :=
      (L.restrict vOrth).radicalQuotientMap.comp
        ((L.restrictCarrierEquiv vOrth).toLinearMap.comp
          ((Submodule.inclusion (L.orthogonal_span_pair_le_singleton v w)).comp
            (L.restrictCarrierEquiv vwOrth).symm.toLinearMap))
    Function.Bijective f ∧
      ∀ x y : L.restrict vwOrth,
        (L.restrict vOrth).radicalQuotient.integralForm (f x) (f y) =
          (L.restrict vwOrth).integralForm x y := by
  intro vOrth vwOrth f
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := (L.restrictCarrierEquiv vwOrth).surjective x
      apply (L.restrictCarrierEquiv vwOrth).symm.injective
      rw [map_zero, LinearEquiv.symm_apply_apply]
      have hy0 : ∀ u : L, L.integralForm (y : L) u = 0 := fun u ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ :=
          mem_sup.mp ((L.isCompl_span_pair_orthogonal hv hvw).codisjoint.eq_top ▸ mem_top :
            u ∈ span ℤ {v, w} ⊔ vwOrth)
        have hya : L.integralForm (y : L) a = 0 :=
          (L.isSymm_integralForm.eq _ _).trans (y.property a ha)
        have hyb : L.integralForm (y : L) b = 0 := by
          have hx' := ((L.restrict vOrth).radicalQuotientMap_eq_zero_iff _).mp hx
          have hmem := ((L.restrict vOrth).mem_radical_iff _).mp hx'
            (1 ⊗ₜ[ℤ] ⟨b, L.orthogonal_span_pair_le_singleton v w hb⟩)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply] at hmem
          rw [L.coe_restrictCarrierEquiv_apply, ← L.form_restrictMap, L.restrictMap_tmul,
            L.restrictMap_tmul, one_smul, one_smul, ← L.integralForm_cast] at hmem
          exact Int.cast_injective (α := ℚ) hmem
        rw [map_add, hya, hyb, add_zero]
      exact Subtype.ext (Subtype.ext (L.form_nondegenerate.1 _ fun u ↦ by
        obtain ⟨s, hs, hsu⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
          Submodule.IsFullLattice.span_eq_top u
        have hsu' : L.form (y : V) (s • u) = 0 := by
          simpa [L.integralForm_cast] using congrArg ((↑) : ℤ → ℚ) (hy0 ⟨s • u, hsu⟩)
        rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul, mul_eq_zero] at hsu'
        exact hsu'.resolve_left (Int.cast_ne_zero.mpr hs)))
    · obtain ⟨x, rfl⟩ := (L.restrict vOrth).radicalQuotientMap_surjective z
      obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv vOrth).surjective x
      refine ⟨L.restrictCarrierEquiv vwOrth (vwOrth.projectionOnto (span ℤ {v, w})
        (L.isCompl_span_pair_orthogonal hv hvw).symm (x' : L)), ?_⟩
      dsimp only [f]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact L.radicalQuotientMap_projectionOnto_orthogonal_span_pair hv hvw x'
  refine ⟨hbij, fun x y ↦ ?_⟩
  obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv vwOrth).surjective x
  obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv vwOrth).surjective y
  simp [f, L.integralForm_restrictCarrierEquiv]

/-- For an isotropic vector `v` and partner `w` (`v² = 0`, `v · w = 1`) in a nondegenerate
integral lattice, the radical quotient of `v^⊥` is canonically isometric to `(ℤv + ℤw)^⊥`. -/
noncomputable def isotropicRadicalQuotientIsometry [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1) :
    Isometry (L.restrict (L.integralForm.orthogonal (ℤ ∙ v))).radicalQuotient
      (L.restrict (L.integralForm.orthogonal (span ℤ {v, w}))) :=
  let h := L.isometry_radicalQuotient_restrict_orthogonal_aux hv hvw
  (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective _ h.1) fun x y ↦ by
    simpa only [LinearEquiv.ofBijective_apply] using h.2 x y).symm

/-- The inverse carrier equivalence of `isotropicRadicalQuotientIsometry` sends a vector in
`(ℤv + ℤw)^⊥` to its class in the radical quotient of `v^⊥`. -/
@[simp]
theorem isotropicRadicalQuotientIsometry_carrierEquiv_symm_apply [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (y : L.integralForm.orthogonal (span ℤ {v, w})) :
    (L.isotropicRadicalQuotientIsometry hv hvw).carrierEquiv.symm (L.restrictCarrierEquiv _ y) =
      (L.restrict _).radicalQuotientMap (L.restrictCarrierEquiv _
        (Submodule.inclusion (L.orthogonal_span_pair_le_singleton v w) y)) := by
  dsimp only [isotropicRadicalQuotientIsometry]
  rw [Isometry.carrierEquiv_symm, LinearEquiv.symm_symm, Isometry.carrierEquiv_ofCarrierEquiv,
    LinearEquiv.ofBijective_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The carrier equivalence of `isotropicRadicalQuotientIsometry` sends the class of `x ∈ v^⊥` to
its projection onto `(ℤv + ℤw)^⊥`. -/
@[simp]
theorem isotropicRadicalQuotientIsometry_carrierEquiv_apply [L.IsNondegenerate]
    {v w : L} (hv : L.integralForm v v = 0) (hvw : L.integralForm v w = 1)
    (x : L.integralForm.orthogonal (ℤ ∙ v)) :
    (L.isotropicRadicalQuotientIsometry hv hvw).carrierEquiv
        ((L.restrict _).radicalQuotientMap (L.restrictCarrierEquiv _ x)) =
      L.restrictCarrierEquiv _
        ((L.integralForm.orthogonal (span ℤ {v, w})).projectionOnto (span ℤ {v, w})
          (L.isCompl_span_pair_orthogonal hv hvw).symm x) := by
  apply (L.isotropicRadicalQuotientIsometry hv hvw).carrierEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, isotropicRadicalQuotientIsometry_carrierEquiv_symm_apply]
  exact (L.radicalQuotientMap_projectionOnto_orthogonal_span_pair hv hvw x).symm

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

/-! ### Splitting off a hyperbolic plane -/

section HyperbolicPair

variable {v w : L} (hv : L.integralForm v v = 0) (hw : L.integralForm w w = 0)
  (hvw : L.integralForm v w = 1)

/-- The integral basis `v, w` of the rationalized span of a hyperbolic pair. -/
private noncomputable def spanPairBasis :
    Basis (Fin 2) ℤ
      (ofIntegralForm (L.integralForm.restrict (span ℤ (Set.range ![v, w])))
        (L.isSymm_integralForm.restrict (span ℤ (Set.range ![v, w])))) :=
  (Basis.span (L.linearIndependent_pair hv hvw)).map (ofIntegralForm.carrierEquiv _ _)

private theorem coe_spanPairBasis (i : Fin 2) :
    (spanPairBasis L hv hvw i : ℚ ⊗[ℤ] span ℤ (Set.range ![v, w])) =
      1 ⊗ₜ[ℤ] (⟨![v, w] i, subset_span (Set.mem_range_self i)⟩ : span ℤ (Set.range ![v, w])) := by
  simp only [spanPairBasis, Basis.map_apply, Basis.span_apply,
    ofIntegralForm.coe_carrierEquiv_apply]

include hw in
private theorem gramMatrix_spanPairBasis :
    (ofIntegralForm (L.integralForm.restrict (span ℤ (Set.range ![v, w])))
      (L.isSymm_integralForm.restrict (span ℤ (Set.range ![v, w])))).gramMatrix
        (spanPairBasis L hv hvw) = !![0, 1; 1, 0] := by
  ext i j
  apply Int.cast_injective (α := ℚ)
  have h := L.integralForm_pair hv hvw i j
  rw [hw] at h
  simp [gramMatrix_apply, integralForm_cast, coe_spanPairBasis, LinearMap.BilinForm.restrict_apply,
    h]

include hw in
/-- The hyperbolic plane is carried onto the rationalized span of a hyperbolic pair, sending the
standard basis to `v, w`. -/
private noncomputable def spanPairIsometry :
    Isometry hyperbolicPlane
      (ofIntegralForm (L.integralForm.restrict (span ℤ (Set.range ![v, w])))
        (L.isSymm_integralForm.restrict (span ℤ (Set.range ![v, w])))) :=
  Isometry.ofGramMatrixEq hyperbolicPlaneBasis (spanPairBasis L hv hvw)
    (by rw [gramMatrix_hyperbolicPlaneBasis, gramMatrix_spanPairBasis L hv hw hvw])

private theorem spanPairIsometry_apply (x : Fin 2 → ℚ) :
    spanPairIsometry L hv hw hvw x =
      x 0 ⊗ₜ[ℤ] (⟨v, subset_span (Set.mem_range_self 0)⟩ : span ℤ (Set.range ![v, w])) +
        x 1 ⊗ₜ[ℤ] (⟨w, subset_span (Set.mem_range_self 1)⟩ : span ℤ (Set.range ![v, w])) := by
  have hx : x = x 0 • ((hyperbolicPlaneBasis 0 : hyperbolicPlane) : Fin 2 → ℚ) +
      x 1 • ((hyperbolicPlaneBasis 1 : hyperbolicPlane) : Fin 2 → ℚ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp [-coe_hyperbolicPlaneBasis, spanPairIsometry, Isometry.ofGramMatrixEq_apply_basis,
    coe_spanPairBasis, TensorProduct.smul_tmul']

/-- **Splitting off a hyperbolic plane.** A hyperbolic pair `v, w` of `L`, that is
`v² = w² = 0` and `v · w = 1`, spans a copy of the hyperbolic plane `U`, and `L` is the orthogonal
sum of that copy and the orthogonal complement of the pair, rationalized in its own ambient
space. -/
noncomputable def hyperbolicPlaneSplittingIsometry :
    Isometry
      (hyperbolicPlane.orthogonalSum
        (ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (span ℤ (Set.range ![v, w]))))
          (L.isSymm_integralForm.restrict
            (L.integralForm.orthogonal (span ℤ (Set.range ![v, w])))))) L :=
  ((spanPairIsometry L hv hw hvw).orthogonalSum (Isometry.refl _)).trans
    (L.orthogonalSplittingIsometry _ (L.bijective_restrict_span_pair hv hvw))

/-- The hyperbolic splitting sends the standard basis of `U` to `v, w`, and a pure tensor of the
orthogonal complement to its underlying scalar multiple. -/
@[simp]
theorem hyperbolicPlaneSplittingIsometry_apply_tmul (x : Fin 2 → ℚ) (r : ℚ)
    (t : L.integralForm.orthogonal (span ℤ (Set.range ![v, w]))) :
    L.hyperbolicPlaneSplittingIsometry hv hw hvw (x, r ⊗ₜ[ℤ] t) =
      x 0 • (v : V) + x 1 • (w : V) + r • ((t : L) : V) := by
  rw [hyperbolicPlaneSplittingIsometry, Isometry.trans_apply, Isometry.orthogonalSum_apply,
    Isometry.refl_apply, spanPairIsometry_apply]
  -- `orthogonalSplittingIsometry_apply_tmul` evaluates only pairs of pure tensors, while the
  -- first coordinate is now `x 0 ⊗ₜ v + x 1 ⊗ₜ w`. Padding the second coordinate to
  -- `r ⊗ₜ t + 0 ⊗ₜ t` writes the pair as the sum of the pure-tensor pairs `(x 0 ⊗ₜ v, r ⊗ₜ t)`
  -- and `(x 1 ⊗ₜ w, 0 ⊗ₜ t)`, and additivity of the isometry evaluates each one.
  rw [show r ⊗ₜ[ℤ] t = r ⊗ₜ[ℤ] t + (0 : ℚ) ⊗ₜ[ℤ] t by simp, ← Prod.mk_add_mk, map_add]
  simp only [orthogonalSplittingIsometry_apply_tmul, zero_smul, add_zero]
  abel

/-- The inverse hyperbolic splitting sends `v` to the first standard basis vector of `U`. -/
@[simp]
theorem hyperbolicPlaneSplittingIsometry_symm_apply_left :
    (L.hyperbolicPlaneSplittingIsometry hv hw hvw).symm (v : V) = (![1, 0], 0) := by
  have h := L.hyperbolicPlaneSplittingIsometry_apply_tmul hv hw hvw ![1, 0] 0 0
  simp only [zero_tmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_smul, zero_smul, add_zero] at h
  rw [← h, Isometry.symm_apply_apply]

/-- The inverse hyperbolic splitting sends `w` to the second standard basis vector of `U`. -/
@[simp]
theorem hyperbolicPlaneSplittingIsometry_symm_apply_right :
    (L.hyperbolicPlaneSplittingIsometry hv hw hvw).symm (w : V) = (![0, 1], 0) := by
  have h := L.hyperbolicPlaneSplittingIsometry_apply_tmul hv hw hvw ![0, 1] 0 0
  simp only [zero_tmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_smul, zero_smul, zero_add, add_zero] at h
  rw [← h, Isometry.symm_apply_apply]

/-- The inverse hyperbolic splitting sends a vector of the orthogonal complement of the pair to its
unit tensor in the second summand. -/
@[simp]
theorem hyperbolicPlaneSplittingIsometry_symm_apply_orthogonal
    (t : L.integralForm.orthogonal (span ℤ (Set.range ![v, w]))) :
    (L.hyperbolicPlaneSplittingIsometry hv hw hvw).symm ((t : L) : V) = (0, 1 ⊗ₜ[ℤ] t) := by
  have h := L.hyperbolicPlaneSplittingIsometry_apply_tmul hv hw hvw 0 1 t
  simp only [Pi.zero_apply, zero_smul, one_smul, zero_add] at h
  rw [← h, Isometry.symm_apply_apply]

end HyperbolicPair

/-! ### The even case -/

/-- **An even unimodular lattice with isotropic rational form splits off a hyperbolic plane.**
It is isometric to `U ⊕ Y`, where `Y` is the rationalized restriction of `L` to some sublattice
`S` and is again even and unimodular. -/
theorem IsUnimodular.exists_isometry_hyperbolicPlane_orthogonalSum {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hE : L.IsEven) (hiso : ¬ L.norm.Anisotropic) :
    ∃ S : Submodule ℤ L,
      (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)).IsEven ∧
      (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)).IsUnimodular ∧
      Nonempty (Isometry (hyperbolicPlane.orthogonalSum
        (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S))) L) := by
  obtain ⟨u, hu, huu⟩ := L.exists_isPrimitive_integralNorm_eq_zero hiso
  rw [integralNorm_apply] at huu
  obtain ⟨w, huw⟩ := hL.exists_integralForm_eq_one hu
  -- The body of `IsEven` is not exposed, so read it pointwise through the identity equivalence.
  obtain ⟨d, hd⟩ := (L.isEven_iff_of_integralForm_equiv _ (.refl ℤ L) fun _ ↦ rfl).mp hE w
  rw [← two_mul] at hd
  obtain ⟨v, w', hvw, hv, hw⟩ :=
    L.isSymm_integralForm.exists_hyperbolic_of_apply_self_eq_zero huu huw hd
  let e := L.hyperbolicPlaneSplittingIsometry hv hw hvw
  refine ⟨_, ?_, ?_, ⟨e⟩⟩
  · exact ((isEven_orthogonalSum_iff _ _).mp (e.isEven_iff.mpr hE)).2
  · exact ((isUnimodular_orthogonalSum_iff _ _).mp (e.isUnimodular_iff.mpr hL)).2

/-! ### The odd case -/

/-- In an odd lattice, a partner `w` of an isotropic vector `v`, with `v · w = 1`, can be replaced
by one of odd norm: if `w` has even norm, so has the plane spanned by `v` and `w`, and adding to
`w` the component of a vector of odd norm in the orthogonal complement of that plane gives one. -/
private theorem exists_odd_partner (hodd : ¬ L.IsEven) {v w : L} (hvv : L.integralForm v v = 0)
    (hvw : L.integralForm v w = 1) :
    ∃ w' : L, Odd (L.integralForm w' w') ∧ L.integralForm v w' = 1 := by
  obtain ⟨x, hx⟩ : ∃ x : L, ¬ Even (L.integralForm x x) :=
    not_forall.mp (mt (L.isEven_iff_of_integralForm_equiv _ (.refl ℤ L) fun _ ↦ rfl).mpr hodd)
  rw [Int.not_even_iff_odd] at hx
  set B := L.integralForm
  have hsymm (x y : L) : B x y = B y x := L.isSymm_integralForm.eq x y
  by_cases hw : Odd (B w w)
  · exact ⟨w, hw, hvw⟩
  rw [Int.not_odd_iff_even] at hw
  -- Decompose `x = p + z` along the plane `P` of `v, w` and its orthogonal complement.
  have hP :=
    L.isCompl_orthogonal_of_restrict_bijective _ (L.bijective_restrict_span_pair hvv hvw)
  obtain ⟨p, hp, z, hz, rfl⟩ := mem_sup.mp (hP.codisjoint.eq_top ▸ mem_top : x ∈ _ ⊔ _)
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hp
  have hvz : B v z = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hz) v
    (subset_span (Set.mem_range_self 0))
  have hwz : B w z = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hz) w
    (subset_span (Set.mem_range_self 1))
  refine ⟨w + z, ?_, by simp [hvw, hvz]⟩
  obtain ⟨k, hk⟩ := hw
  have hnorm : B (c 0 • v + c 1 • w + z) (c 0 • v + c 1 • w + z) =
      2 * (c 0 * c 1 + c 1 * c 1 * k) + B z z := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hvz, hwz, hsymm z v, hsymm z w, hvv, hvw, hsymm w v, hk]
    ring
  have hwzwz : B (w + z) (w + z) = 2 * k + B z z := by
    simp only [map_add, LinearMap.add_apply, hwz, hsymm z w, hk]
    ring
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx
  rw [hnorm] at hx
  rw [hwzwz]
  exact (even_two_mul k).add_odd ((Int.odd_add'.mp hx).mpr (even_two_mul _))

/-- In an odd unimodular lattice with isotropic rational form, for either sign `ε = ±1` there are
orthogonal vectors `u, y` with `u² = ε` and `y² = -ε`. -/
theorem IsUnimodular.exists_integralForm_eq_and_eq_neg {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hodd : ¬ L.IsEven) (hiso : ¬ L.norm.Anisotropic) {ε : ℤ}
    (hε : IsUnit ε) :
    ∃ u y : L, L.integralForm u u = ε ∧ L.integralForm y y = -ε ∧ L.integralForm u y = 0 := by
  obtain ⟨v, hv, hvv⟩ := L.exists_isPrimitive_integralNorm_eq_zero hiso
  rw [integralNorm_apply] at hvv
  obtain ⟨w, hvw⟩ := hL.exists_integralForm_eq_one hv
  obtain ⟨w', ⟨k, hk⟩, hvw'⟩ := L.exists_odd_partner hodd hvv hvw
  set B := L.integralForm
  have hsymm (x y : L) : B x y = B y x := L.isSymm_integralForm.eq x y
  -- Correct `w'` along `v` to a vector `u` of norm `ε` with `v · u = 1`; then `y = v - ε u`.
  have hεε : ε * ε = 1 := by
    rcases Int.isUnit_iff.mp hε with rfl | rfl <;> norm_num
  obtain ⟨m, hm⟩ : Odd ε := by
    rcases Int.isUnit_iff.mp hε with rfl | rfl <;> decide
  let u := w' + (m - k) • v
  have hwv' : B w' v = 1 := by rw [hsymm]; exact hvw'
  have hvu : B v u = 1 := by simp [u, hvw', hvv]
  have huv : B u v = 1 := by rw [hsymm]; exact hvu
  have huu : B u u = ε := by
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hk, hvv, hvw', hwv', hm]
    ring
  refine ⟨u, v - ε • u, huu, ?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hvv,
      hvu, huv, huu]
    linear_combination ε * hεε
  · simp only [map_sub, map_smul, smul_eq_mul, huv, huu]
    linear_combination -hεε

/-- **An odd unimodular lattice with isotropic rational form splits off `⟨ε⟩` with odd
complement.** For either sign `ε = ±1` it is isometric to `⟨ε⟩ ⊕ Y`, where `Y` is the
rationalized restriction of `L` to some sublattice `S`, is unimodular, and contains a vector of
norm `-ε`. -/
theorem IsUnimodular.exists_isometry_rankOne_orthogonalSum {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hodd : ¬ L.IsEven) (hiso : ¬ L.norm.Anisotropic) {ε : ℤ}
    (hε : IsUnit ε) :
    ∃ S : Submodule ℤ L,
      (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)).IsUnimodular ∧
      (∃ y : ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S),
        (ofIntegralForm (L.integralForm.restrict S)
          (L.isSymm_integralForm.restrict S)).integralNorm y = -ε) ∧
      Nonempty (Isometry ((rankOne ε).orthogonalSum
        (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S))) L) := by
  obtain ⟨u, y, huu, hyy, huy⟩ := hL.exists_integralForm_eq_and_eq_neg hodd hiso hε
  have hu : IsUnit (L.integralForm u u) := huu ▸ hε
  have e := L.unitNormSplittingIsometry u hu
  rw [ofGramMatrix_singleton_eq_rankOne ε huu] at e
  have hy : y ∈ L.integralForm.orthogonal (ℤ ∙ u) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hn
    simp [huy]
  refine ⟨L.integralForm.orthogonal (ℤ ∙ u), ?_, ⟨ofIntegralForm.carrierEquiv _ _ ⟨y, hy⟩, ?_⟩, ⟨e⟩⟩
  · exact ((isUnimodular_orthogonalSum_iff _ _).mp (e.isUnimodular_iff.mpr hL)).2
  · rw [integralNorm_apply, ofIntegralForm.integralForm_carrierEquiv,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    exact hyy

end TauCeti.IntegralLattice
