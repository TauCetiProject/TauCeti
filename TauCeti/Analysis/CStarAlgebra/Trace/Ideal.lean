/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain

/-!
# Extension by infinity of a trace on a closed ideal

Let `I` be a closed two-sided ideal of a C⋆-algebra `B` and let `σ` be a trace on the C⋆-algebra
`I` (`TauCeti.IsTrace`). The **extension by infinity** of `σ` is the map `B → [0, ∞]` that is `σ`
on `I` and `∞` outside `I`, written `Function.extend ((↑) : I → B) σ ⊤`; its values are given by
`Function.extend_val_apply` and `Function.extend_val_apply'`. It is a trace on `B`: the
ideal `I` is hereditary, which gives additivity on `B₊`, and `x⋆x ∈ I` iff `x ∈ I` iff `xx⋆ ∈ I`,
which gives the trace identity.

The extension has the same square-integrable elements, domain and linear extension as `σ`, it is
faithful iff `σ` is, and it is lower semicontinuous on `B₊` iff `σ` is lower semicontinuous on
`I₊`. It is densely defined only if `I = B`. A semifinite `σ` need not have a semifinite extension:
the extension of the zero trace is semifinite only if `I = B`. So every proper closed two-sided
ideal gives a lower semicontinuous trace that is not semifinite.

## Main results

* `TauCeti.eqOn_extend_coe_top`: a map that is `∞` outside `I` is the extension of its restriction.
* `TauCeti.IsTrace.extend_coe_top`: the extension is a trace.
* `TauCeti.finitePart_extend_coe_top`, `TauCeti.sqIntegrable_extend_coe_top`,
  `TauCeti.domain_extend_coe_top`, `TauCeti.IsTrace.linearMap_extend_coe_top`: its finite part,
  square-integrable elements, domain and linear extension.
* `TauCeti.isFaithful_extend_coe_top_iff`, `TauCeti.lowerSemicontinuousOn_extend_coe_top_iff`:
  the extension is faithful, respectively lower semicontinuous on `B₊`, iff `σ` is.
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

/-- The extension by infinity is finite exactly at the elements of `I` at which `σ` is finite. -/
private theorem extend_coe_top_lt_top_iff {x : B} :
    Function.extend ((↑) : I → B) σ ⊤ x < ∞ ↔ ∃ y : I, σ y < ∞ ∧ (y : B) = x := by
  by_cases hx : x ∈ I
  · rw [Function.extend_val_apply hx]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  · simp only [extend_coe_top_of_notMem hx, lt_self_iff_false, false_iff]
    rintro ⟨y, -, rfl⟩
    exact hx y.property

/-- A map that is `∞` outside `I` is the extension by infinity of its restriction to `I`. This is
stated on a set `C`, in applications the positive cone. -/
theorem eqOn_extend_coe_top {τ : B → ℝ≥0∞} {C : Set B} (hτ : ∀ x ∈ C, x ∉ I → τ x = ∞) :
    Set.EqOn (Function.extend ((↑) : I → B) (fun x : I ↦ τ x) ⊤) τ C := by
  intro x hx
  by_cases h : x ∈ I
  · rw [Function.extend_val_apply h]
  · rw [extend_coe_top_of_notMem h, hτ x hx h]

variable [hI : IsClosed (I : Set B)]

/-- The square-integrable elements of the extension by infinity of `σ` are those of `σ`. -/
theorem sqIntegrable_extend_coe_top :
    sqIntegrable (Function.extend ((↑) : I → B) σ ⊤) = (↑) '' sqIntegrable σ := by
  ext x
  by_cases hx : x ∈ I
  · lift x to I using hx
    -- The product and the star of `I` are those of `B`.
    have h : star (x : B) * x = ((star x * x : I) : B) := rfl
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
  rw [mem_finitePart, extend_coe_top_lt_top_iff]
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
theorem isFaithful_extend_coe_top_iff :
    IsFaithful (Function.extend ((↑) : I → B) σ ⊤) ↔ IsFaithful σ := by
  refine ⟨fun h ↦ isFaithful_iff.2 fun x hx h0 ↦ ?_, fun h ↦ isFaithful_iff.2 fun x hx h0 ↦ ?_⟩
  · exact Subtype.ext (h.eq_zero (x := (x : B)) hx (by rwa [Subtype.val_injective.extend_apply]))
  · by_cases hxI : x ∈ I
    · rw [Function.extend_val_apply hxI] at h0
      exact congrArg Subtype.val (h.eq_zero hx h0)
    · simp [extend_coe_top_of_notMem hxI] at h0

/-- The extension by infinity of `σ` is lower semicontinuous on the positive cone iff `σ` is. -/
theorem lowerSemicontinuousOn_extend_coe_top_iff :
    LowerSemicontinuousOn (Function.extend ((↑) : I → B) σ ⊤) {x | 0 ≤ x} ↔
      LowerSemicontinuousOn σ {x | 0 ≤ x} := by
  refine ⟨fun h ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · have := h.comp continuous_subtypeVal.continuousOn (t := {x : I | 0 ≤ x}) fun _ hx ↦ hx
    simpa only [Function.comp_def, Subtype.val_injective.extend_apply] using this
  beta_reduce at ht ⊢
  by_cases hxI : x ∈ I
  · -- Near a point of `I`, the extension is large on `I` by hypothesis and `∞` outside `I`.
    rw [Function.extend_val_apply hxI] at ht
    have hev := eventually_nhdsWithin_iff.1 (h ⟨x, hxI⟩ hx t ht)
    rw [IsInducing.subtypeVal.nhds_eq_comap, eventually_comap] at hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, eventually_mem_nhdsWithin] with y hy hy₀
    by_cases hyI : y ∈ I
    · rw [Function.extend_val_apply hyI]
      exact hy ⟨y, hyI⟩ rfl hy₀
    · exact (extend_coe_top_of_notMem hyI).symm ▸ ht.trans_le le_top
  · -- The complement of `I` is open, and the extension is `∞` there.
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hI.isOpen_compl.mem_nhds hxI)] with y hy
    exact (extend_coe_top_of_notMem hy).symm ▸ ht.trans_le le_top

/-- The extension by infinity of `σ` is semifinite iff `σ` is semifinite and, for every positive `x`
outside `I`, the values of `σ` at the positive elements of `I` below `x` are unbounded. -/
theorem isSemifinite_extend_coe_top_iff :
    IsSemifinite (Function.extend ((↑) : I → B) σ ⊤) ↔ IsSemifinite σ ∧
      ∀ x, 0 ≤ x → x ∉ I → ⨆ (y : I) (_ : 0 ≤ y ∧ (y : B) ≤ x), σ y = ∞ := by
  have key (x : B) : ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ Function.extend ((↑) : I → B) σ ⊤ y < ∞),
      Function.extend ((↑) : I → B) σ ⊤ y =
        ⨆ (y : I) (_ : 0 ≤ y ∧ (y : B) ≤ x ∧ σ y < ∞), σ y := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · obtain ⟨z, hz, rfl⟩ := extend_coe_top_lt_top_iff.1 hy.2.2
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
      rw [Function.extend_val_apply h, Function.extend_val_apply hxI, Function.extend_val_apply hyI]
      exact hσ.map_add_of_nonneg (x := ⟨x, hxI⟩) (y := ⟨y, hyI⟩) hx hy
    · rw [extend_coe_top_of_notMem h, eq_comm, ENNReal.add_eq_top]
      by_contra! hxy
      exact h (I.add_mem (by_contra fun hxI ↦ hxy.1 (extend_coe_top_of_notMem hxI))
        (by_contra fun hyI ↦ hxy.2 (extend_coe_top_of_notMem hyI)))
  map_nnreal_smul_of_nonneg c x hx := by
    have hsmul (r : ℝ) {y : B} (hy : y ∈ I) : r • y ∈ I := by
      rw [← Complex.coe_smul]
      exact I.smul_mem_of_isClosed _ hy
    by_cases hxI : x ∈ I
    · rw [Function.extend_val_apply hxI, Function.extend_val_apply (hsmul _ hxI)]
      exact hσ.map_nnreal_smul_of_nonneg c (x := ⟨x, hxI⟩) hx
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
    · rw [Function.extend_val_apply (I.star_mul_self_mem_iff_of_isClosed.2 hx),
        Function.extend_val_apply (I.mul_star_self_mem_iff_of_isClosed.2 hx)]
      exact hσ.map_star_mul_self ⟨x, hx⟩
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
  have hmem (w : domain σ) : ((w : I) : B) ∈ domain (Function.extend ((↑) : I → B) σ ⊤) := by
    rw [domain_extend_coe_top]
    exact Submodule.mem_map.2 ⟨w, w.property, by simp⟩
  let ψ : domain σ →ₗ[ℂ] domain (Function.extend ((↑) : I → B) σ ⊤) :=
    { toFun w := ⟨(w : I), hmem w⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine LinearMap.congr_fun (hσ.eq_linearMap (f := hσ.extend_coe_top.linearMap ∘ₗ ψ) ?_) z
  intro x hx
  have hx' : (x : B) ∈ finitePart (Function.extend ((↑) : I → B) σ ⊤) := by
    rw [finitePart_extend_coe_top]
    exact Set.mem_image_of_mem _ hx
  exact (hσ.extend_coe_top.linearMap_apply_of_mem_finitePart hx').trans
    (by rw [Subtype.val_injective.extend_apply])

end TauCeti
