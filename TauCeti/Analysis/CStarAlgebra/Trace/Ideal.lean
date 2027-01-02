/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import TauCeti.Logic.Function.Extend

/-!
# Extension by infinity of a trace on a closed ideal

Let `I` be a closed two-sided ideal of a C⋆-algebra `B` and let `σ` be a trace on the C⋆-algebra
`I` (`TauCeti.IsTrace`). The **extension by infinity** of `σ` is the map `B → [0, ∞]` that is `σ`
on `I` and `∞` outside `I`, written `Function.extend ((↑) : I → B) σ ⊤`; its values are given by
`Function.extend_val_apply` and `Function.extend_val_apply'`. It is a trace on `B`: the
ideal `I` is hereditary, which gives additivity on `B₊`, and `x⋆x ∈ I` iff `x ∈ I` iff `xx⋆ ∈ I`,
which gives the trace identity.

The extension has the same square-integrable elements, domain and linear extension as `σ`, it is
faithful iff `σ` is, and it is lower semicontinuous on `B₊` iff `σ` is lower semicontinuous on `I₊`
(`Topology.IsClosedEmbedding.lowerSemicontinuousOn_extend_top_iff`). It is densely defined only if
`I = B`. A semifinite `σ` need not have a semifinite extension: the extension of the zero trace is
semifinite only if `I = B`. So every proper closed two-sided ideal gives a lower semicontinuous
trace that is not semifinite.

## Main results

* `TauCeti.IsTrace.extend_coe_top`: the extension is a trace.
* `TauCeti.finitePart_extend_coe_top`, `TauCeti.sqIntegrable_extend_coe_top`,
  `TauCeti.domain_extend_coe_top`, `TauCeti.IsTrace.linearMap_extend_coe_top`: its finite part,
  square-integrable elements, domain and linear extension.
* `TauCeti.isFaithful_extend_coe_top_iff`: the extension is faithful iff `σ` is.
* `TauCeti.isDenselyDefined_extend_coe_top_iff`: it is densely defined iff `I = ⊤` and `σ` is.
* `TauCeti.isSemifinite_extend_coe_top_iff`: it is semifinite iff `σ` is and
  `sup {σ(y) : y ∈ I₊, y ≤ x} = ∞` for all `x ∈ B₊ ∖ I`.
* `TauCeti.isSemifinite_extend_coe_top_zero_iff`: for `σ = 0` it is semifinite iff `I = ⊤`.
-/

public section

open scoped ENNReal NNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] {I : TwoSidedIdeal B} {σ : I → ℝ≥0∞}

/-- `Function.extend_val_apply'` with the value written as `∞`. -/
private theorem extend_coe_top_of_notMem {x : B} (hx : x ∉ I) :
    Function.extend ((↑) : I → B) σ ⊤ x = ∞ :=
  Function.extend_val_apply' hx

variable [hI : IsClosed (I : Set B)]

/-- The square-integrable elements of the extension by infinity of `σ` are those of `σ`. -/
theorem sqIntegrable_extend_coe_top :
    sqIntegrable (Function.extend ((↑) : I → B) σ ⊤) = (↑) '' sqIntegrable σ := by
  ext x
  by_cases hx : x ∈ I
  · lift x to I using hx
    have h : star (x : B) * x = ((star x * x : I) : B) := by
      rw [← I.starAlgHom_apply (star x * x), map_mul, map_star, I.starAlgHom_apply]
    rw [mem_sqIntegrable, h, Subtype.val_injective.extend_apply]
    simp [mem_sqIntegrable]
  · have hx' := mt I.star_mul_self_mem_iff_of_isClosed.1 hx
    simp only [mem_sqIntegrable, extend_coe_top_of_notMem hx', lt_self_iff_false, false_iff]
    rintro ⟨y, -, rfl⟩
    exact hx y.property

variable [PartialOrder B]

/-- The finite part of the extension by infinity of `σ` is that of `σ`. -/
theorem finitePart_extend_coe_top :
    finitePart (Function.extend ((↑) : I → B) σ ⊤) = (↑) '' finitePart σ := by
  ext x
  rw [mem_finitePart, Subtype.val_injective.extend_top_lt_top_iff]
  constructor
  · rintro ⟨h, y, hy, rfl⟩
    exact ⟨y, mem_finitePart.2 ⟨h, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_finitePart.1 hy).1, y, (mem_finitePart.1 hy).2, rfl⟩

/-- The domain of the extension by infinity of `σ` is that of `σ`. -/
theorem domain_extend_coe_top :
    domain (Function.extend ((↑) : I → B) σ ⊤) =
      (domain σ).map (I.starAlgHom : I →ₗ[ℂ] B) := by
  rw [domain_def, domain_def, finitePart_extend_coe_top, Submodule.map_span]
  simp

/-- The extension by infinity of `σ` is faithful iff `σ` is. -/
@[simp]
theorem isFaithful_extend_coe_top_iff :
    IsFaithful (Function.extend ((↑) : I → B) σ ⊤) ↔ IsFaithful σ := by
  refine ⟨fun h ↦ isFaithful_iff.2 fun x hx h0 ↦ ?_, fun h ↦ isFaithful_iff.2 fun x hx h0 ↦ ?_⟩
  · exact Subtype.ext (h.eq_zero (x := (x : B)) hx (by rwa [Subtype.val_injective.extend_apply]))
  · by_cases hxI : x ∈ I
    · rw [Function.extend_val_apply hxI] at h0
      exact congrArg Subtype.val (h.eq_zero hx h0)
    · simp [extend_coe_top_of_notMem hxI] at h0

/-- The extension by infinity of `σ` is semifinite iff `σ` is semifinite and, for every positive `x`
outside `I`, the values of `σ` at the positive elements of `I` below `x` are unbounded. -/
theorem isSemifinite_extend_coe_top_iff :
    IsSemifinite (Function.extend ((↑) : I → B) σ ⊤) ↔ IsSemifinite σ ∧
      ∀ x, 0 ≤ x → x ∉ I → ⨆ (y : I) (_ : 0 ≤ y ∧ (y : B) ≤ x), σ y = ∞ := by
  have key (x : B) : ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ Function.extend ((↑) : I → B) σ ⊤ y < ∞),
      Function.extend ((↑) : I → B) σ ⊤ y =
        ⨆ (y : I) (_ : 0 ≤ y ∧ (y : B) ≤ x ∧ σ y < ∞), σ y := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · obtain ⟨z, hz, rfl⟩ := Subtype.val_injective.extend_top_lt_top_iff.1 hy.2.2
      rw [Subtype.val_injective.extend_apply]
      exact le_iSup₂_of_le z ⟨hy.1, hy.2.1, hz⟩ le_rfl
    · have hσ : Function.extend ((↑) : I → B) σ ⊤ y = σ y := Function.extend_val_apply y.property
      exact le_iSup₂_of_le (y : B) ⟨hy.1, hy.2.1, hσ.trans_lt hy.2.2⟩ hσ.ge
  rw [isSemifinite_iff, isSemifinite_iff]
  simp only [key]
  refine ⟨fun h ↦ ⟨fun x hx ↦ by simpa using h (x := (x : B)) hx, fun x hx hxI ↦ ?_⟩,
    fun h x hx ↦ ?_⟩
  · rw [← top_le_iff, ← extend_coe_top_of_notMem (σ := σ) hxI, h hx]
    exact iSup₂_le fun y hy ↦ le_iSup₂_of_le y ⟨hy.1, hy.2.1⟩ le_rfl
  · by_cases hxI : x ∈ I
    · rw [Function.extend_val_apply hxI]
      exact h.1 (x := ⟨x, hxI⟩) hx
    · refine (extend_coe_top_of_notMem hxI).trans (top_le_iff.1 ?_).symm
      refine (h.2 x hx hxI).ge.trans <| iSup₂_le fun y hy ↦ (h.1 hy.1).trans_le <|
        iSup₂_le fun z hz ↦ ?_
      have hzy : (z : B) ≤ y := hz.2.1
      exact le_iSup₂_of_le z ⟨hz.1, hzy.trans hy.2, hz.2.2⟩ le_rfl

variable [StarOrderedRing B]

/-- **Extension by infinity**: a trace on a closed two-sided ideal, extended by `∞`, is a trace. -/
protected theorem IsTrace.extend_coe_top (hσ : IsTrace σ) :
    IsTrace (Function.extend ((↑) : I → B) σ ⊤) where
  map_add_of_nonneg x y hx hy := by
    by_cases h : x + y ∈ I
    · have hxI := isHereditary_def.1 I.isHereditary_of_isClosed hx (le_add_of_nonneg_right hy) h
      have hyI := isHereditary_def.1 I.isHereditary_of_isClosed hy (le_add_of_nonneg_left hx) h
      lift x to I using hxI
      lift y to I using hyI
      rw [← I.starAlgHom_apply x, ← I.starAlgHom_apply y, ← map_add]
      simp only [I.starAlgHom_apply, Subtype.val_injective.extend_apply]
      exact hσ.map_add_of_nonneg hx hy
    · rw [extend_coe_top_of_notMem h, eq_comm, ENNReal.add_eq_top]
      by_contra! hxy
      exact h (I.add_mem (by_contra fun hxI ↦ hxy.1 (extend_coe_top_of_notMem hxI))
        (by_contra fun hyI ↦ hxy.2 (extend_coe_top_of_notMem hyI)))
  map_nnreal_smul_of_nonneg c x hx := by
    have hsmul (r : ℝ) {y : B} (hy : y ∈ I) : r • y ∈ I := by
      rw [← Complex.coe_smul]
      exact I.smul_mem_of_isClosed _ hy
    by_cases hxI : x ∈ I
    · lift x to I using hxI
      rw [← Complex.coe_smul, ← I.coe_smul_complex, Complex.coe_smul,
        Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
      exact hσ.map_nnreal_smul_of_nonneg c hx
    · rcases eq_or_ne c 0 with rfl | hc
      · have h0 : Function.extend ((↑) : I → B) σ ⊤ 0 = 0 :=
          (Function.extend_val_apply I.zero_mem).trans hσ.map_zero
        simp [h0]
      · have hcI : (c : ℝ) • x ∉ I := fun h ↦ hxI <| by
          simpa [smul_smul, hc] using hsmul (c : ℝ)⁻¹ h
        rw [extend_coe_top_of_notMem hxI, extend_coe_top_of_notMem hcI,
          ENNReal.mul_top (by simpa using hc)]
  map_star_mul_self x := by
    by_cases hx : x ∈ I
    · lift x to I using hx
      rw [← I.starAlgHom_apply x, ← map_star, ← map_mul, ← map_mul]
      simp only [I.starAlgHom_apply, Subtype.val_injective.extend_apply]
      exact hσ.map_star_mul_self x
    · rw [extend_coe_top_of_notMem (mt I.star_mul_self_mem_iff_of_isClosed.1 hx),
        extend_coe_top_of_notMem (mt I.mul_star_self_mem_iff_of_isClosed.1 hx)]

/-- The extension by infinity of `σ` is densely defined iff the ideal is everything and `σ` is
densely defined. -/
theorem isDenselyDefined_extend_coe_top_iff :
    IsDenselyDefined (Function.extend ((↑) : I → B) σ ⊤) ↔ I = ⊤ ∧ IsDenselyDefined σ := by
  rw [isDenselyDefined_iff, isDenselyDefined_iff, finitePart_extend_coe_top,
    IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine ⟨fun h ↦ ⟨eq_top_iff.2 fun b _ ↦ ?_, fun x hx ↦ h hx⟩, ?_⟩
  · have hsub : ((↑) '' finitePart σ : Set B) ⊆ I := by
      rintro _ ⟨y, -, rfl⟩
      exact y.property
    have hb := closure_minimal hsub hI (h (star_mul_self_nonneg b))
    exact I.star_mul_self_mem_iff_of_isClosed.1 hb
  · rintro ⟨rfl, h⟩ x hx
    -- The order of `⊤` is that of `B`, restricted to the subtype.
    exact h (show (0 : (⊤ : TwoSidedIdeal B)) ≤ ⟨x, trivial⟩ from hx)

/-- The trace that is `0` on `I` and `∞` outside `I` is semifinite iff `I` is everything. -/
@[simp]
theorem isSemifinite_extend_coe_top_zero_iff :
    IsSemifinite (Function.extend ((↑) : I → B) (0 : I → ℝ≥0∞) ⊤) ↔ I = ⊤ := by
  rw [isSemifinite_extend_coe_top_iff]
  refine ⟨fun h ↦ eq_top_iff.2 fun b _ ↦ by_contra fun hb ↦ ?_, ?_⟩
  · simpa using h.2 _ (star_mul_self_nonneg b) (mt I.star_mul_self_mem_iff_of_isClosed.1 hb)
  · rintro rfl
    exact ⟨IsTrace.zero.isSemifinite_of_lt_top (by simp), fun x _ hx ↦ (hx trivial).elim⟩

/-- On the domain of `σ`, the linear extension of the extension by infinity is that of `σ`. -/
@[simp]
theorem IsTrace.linearMap_extend_coe_top (hσ : IsTrace σ) (z : domain σ)
    (hz : ((z : I) : B) ∈ domain (Function.extend ((↑) : I → B) σ ⊤)) :
    hσ.extend_coe_top.linearMap ⟨(z : I), hz⟩ = hσ.linearMap z := by
  let ψ : domain σ →ₗ[ℂ] domain (Function.extend ((↑) : I → B) σ ⊤) :=
    (I.starAlgHom : I →ₗ[ℂ] B).restrict fun w hw ↦ by
      rw [domain_extend_coe_top]
      exact Submodule.mem_map_of_mem hw
  have hψ (w : domain σ) : (ψ w : B) = (w : I) := by simp [ψ]
  have hz' : ψ z = ⟨(z : I), hz⟩ := Subtype.ext (hψ z)
  rw [← hz']
  refine LinearMap.congr_fun (hσ.eq_linearMap (f := hσ.extend_coe_top.linearMap ∘ₗ ψ) ?_) z
  intro x hx
  have hx' : (x : B) ∈ finitePart (Function.extend ((↑) : I → B) σ ⊤) := by
    rw [finitePart_extend_coe_top]
    exact Set.mem_image_of_mem _ hx
  have hψx : ψ ⟨x, finitePart_subset_domain hx⟩ = ⟨(x : B), finitePart_subset_domain hx'⟩ :=
    Subtype.ext (hψ _)
  rw [LinearMap.comp_apply, hψx, hσ.extend_coe_top.linearMap_apply_of_mem_finitePart hx',
    Subtype.val_injective.extend_apply]

end TauCeti
