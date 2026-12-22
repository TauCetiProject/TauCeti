/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Orthogonal subspaces and null hyperplanes

Let `b` be a bilinear form on a finite-dimensional space `V` over a linearly ordered field. For
nondegenerate reflexive `b`, Mathlib supplies `dim W + dim W^⊥ = dim V` and `(W^⊥)^⊥ = W`; for
reflexive `b` whose restriction `b|W` is nondegenerate, it gives `V = W ⊕ W^⊥`. The radical
`W ∩ W^⊥` of `b|W` (`LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal`) and the
additivity of the inertia indices over `W` and `W^⊥`
(`LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal`) are in the general
orthogonal-complement and signature files. This file treats hyperplanes.

For a reflexive form and a vector `x` of nonzero square, the inertia indices of `b` split over the
line `K x` and the hyperplane `x^⊥`, so a vector of negative square gives `x^⊥` the indices
`(p, q − 1)` and one of positive square `(p − 1, q)`, where `(p, q)` are the indices of `b`.

For a nondegenerate `b` and a covector `ξ`, write `ξ^♯ = (b.toDual hb).symm ξ` for the vector
with `b ξ^♯ = ξ`. Then `ker ξ = (K ξ^♯)^⊥`. The remaining results need `b` reflexive as well as
nondegenerate. Then `(ker ξ)^⊥ = K ξ^♯`; for `ξ ≠ 0`, the restriction of `b` to the hyperplane
`ker ξ` is degenerate exactly when `ξ^♯` is null, and then its radical is the line `K ξ^♯`. A
negative normal (`b ξ^♯ ξ^♯ < 0`) gives `ker ξ` the indices `(p, q − 1)` and a positive normal
`(p − 1, q)`. For symmetric nondegenerate `b`, a null normal gives `(p − 1, q − 1)`; these are
also the indices of the quotient of `ker ξ` by its radical, by `QuadraticForm.sigPos_lift_radical`
and `QuadraticForm.sigNeg_lift_radical`.

## Main results

* `LinearMap.BilinForm.sigPos_sigNeg_eq_add_restrict_orthogonal_span`: for `b x x ≠ 0`, the
  indices of `b` split over `K x` and `x^⊥`.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_of_neg` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_of_pos`: the indices of `x^⊥` for a
  vector `x` of negative or positive square.
* `LinearMap.BilinForm.ker_eq_orthogonal_span_toDual_symm` and
  `LinearMap.BilinForm.orthogonal_ker_eq_span_toDual_symm`: `ker ξ = (K ξ^♯)^⊥` and
  `(ker ξ)^⊥ = K ξ^♯`.
* `LinearMap.BilinForm.restrict_ker_nondegenerate_iff` and
  `LinearMap.BilinForm.map_subtype_ker_restrict_ker_eq_span`: `b|ker ξ` is degenerate iff `ξ^♯` is
  null, and then its radical is `K ξ^♯`.
* `LinearMap.BilinForm.exists_orthogonal_eq_span_of_finrank_add_one`: for nondegenerate `b`, the
  orthogonal complement of a hyperplane is a line.
* `LinearMap.BilinForm.not_restrict_nondegenerate_iff_orthogonal_le` and
  `LinearMap.BilinForm.not_restrict_nondegenerate_iff_exists_orthogonal_eq_span`: for a
  hyperplane `W`, given by its dimension, `b|W` is degenerate iff `W^⊥ ≤ W`, and iff `W^⊥` is the
  line spanned by a null vector.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_of_not_nondegenerate`: the indices of a degenerate
  hyperplane are `(p − 1, q − 1)`.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_neg`,
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_pos` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_null`: the indices of `ker ξ` for a negative,
  positive or null normal.
-/

public section

open Module QuadraticMap

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : LinearMap.BilinForm K V}

section Index

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V]

/-- For a reflexive form and a vector `x` of nonzero square, each inertia index of `b` is the sum
of those of the line `K x` and of the hyperplane `x^⊥`. -/
theorem sigPos_sigNeg_eq_add_restrict_orthogonal_span (hb : b.IsRefl) {x : V} (hx : b x x ≠ 0) :
    sigPos b.toQuadraticMap = sigPos (b.restrict (K ∙ x)).toQuadraticMap +
        sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap ∧
      sigNeg b.toQuadraticMap = sigNeg (b.restrict (K ∙ x)).toQuadraticMap +
        sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap := by
  have hW : (b.restrict (K ∙ x)).Nondegenerate :=
    b.nondegenerate_restrict_of_disjoint_orthogonal hb
      (isCompl_span_singleton_orthogonal hx).disjoint
  exact ⟨sigPos_toQuadraticMap_eq_add_restrict_orthogonal hb hW,
    sigNeg_toQuadraticMap_eq_add_restrict_orthogonal hb hW⟩

/-- For a reflexive form and a vector `x` of negative square, the hyperplane `x^⊥` keeps the
positive index of `b` and has negative index one less. -/
theorem sigPos_sigNeg_restrict_orthogonal_span_of_neg (hb : b.IsRefl) {x : V} (hx : b x x < 0) :
    sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigPos b.toQuadraticMap ∧
      sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_eq_add_restrict_orthogonal_span hb hx.ne
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_neg hx
  omega

/-- For a reflexive form and a vector `x` of positive square, the hyperplane `x^⊥` has positive
index one less than `b` and keeps its negative index. -/
theorem sigPos_sigNeg_restrict_orthogonal_span_of_pos (hb : b.IsRefl) {x : V} (hx : 0 < b x x) :
    sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigNeg b.toQuadraticMap := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_eq_add_restrict_orthogonal_span hb hx.ne'
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_pos hx
  omega

end Index

section Covector

variable [FiniteDimensional K V] (hb : b.Nondegenerate)

include hb in
/-- The kernel of a covector `ξ` is the orthogonal complement of `ξ^♯`. -/
theorem ker_eq_orthogonal_span_toDual_symm (ξ : Module.Dual K V) :
    LinearMap.ker ξ = b.orthogonal (K ∙ (b.toDual hb).symm ξ) := by
  rw [orthogonal_span_singleton_eq_toLin_ker]
  exact congrArg LinearMap.ker ((b.toDual hb).apply_symm_apply ξ).symm

include hb in
/-- The orthogonal complement of the kernel of a covector `ξ` is the line `K ξ^♯`. -/
theorem orthogonal_ker_eq_span_toDual_symm (hr : b.IsRefl) (ξ : Module.Dual K V) :
    b.orthogonal (LinearMap.ker ξ) = K ∙ (b.toDual hb).symm ξ := by
  rw [ker_eq_orthogonal_span_toDual_symm hb, orthogonal_orthogonal hb hr]

include hb in
/-- The restriction of a reflexive nondegenerate form to the kernel of a nonzero covector `ξ` is
nondegenerate exactly when `ξ^♯` is not null. -/
theorem restrict_ker_nondegenerate_iff (hr : b.IsRefl) {ξ : Module.Dual K V} (hξ : ξ ≠ 0) :
    (b.restrict (LinearMap.ker ξ)).Nondegenerate ↔
      b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) ≠ 0 := by
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hr, orthogonal_ker_eq_span_toDual_symm hb hr]
  refine ⟨fun h hxx ↦ ?_, fun hxx ↦ ?_⟩
  · have hmem : (b.toDual hb).symm ξ ∈ LinearMap.ker ξ := by
      rwa [LinearMap.mem_ker, ← apply_toDual_symm_apply (hB := hb) ξ]
    have h0 := (Submodule.disjoint_def.mp h.disjoint) _ hmem (Submodule.mem_span_singleton_self _)
    exact hξ (by simpa using h0)
  · rw [ker_eq_orthogonal_span_toDual_symm hb]
    exact (isCompl_span_singleton_orthogonal hxx).symm

include hb in
/-- When `ξ^♯` is null, the radical of the restriction of a reflexive nondegenerate form to the
kernel of `ξ` is the line `K ξ^♯`. -/
theorem map_subtype_ker_restrict_ker_eq_span (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) = 0) :
    (LinearMap.ker (b.restrict (LinearMap.ker ξ))).map (LinearMap.ker ξ).subtype =
      K ∙ (b.toDual hb).symm ξ := by
  rw [map_subtype_ker_restrict_eq_inf_orthogonal hr, orthogonal_ker_eq_span_toDual_symm hb hr,
    inf_eq_right, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    ← apply_toDual_symm_apply (hB := hb) ξ]
  exact hxx

variable [LinearOrder K] [IsStrictOrderedRing K]

include hb in
/-- **Negative normal.** If `ξ^♯` has negative square, the kernel of `ξ` keeps the positive
index of a reflexive nondegenerate form and has negative index one less. -/
theorem sigPos_sigNeg_restrict_ker_of_neg (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) < 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  rw [ker_eq_orthogonal_span_toDual_symm hb ξ]
  exact sigPos_sigNeg_restrict_orthogonal_span_of_neg hr hxx

include hb in
/-- **Positive normal.** If `ξ^♯` has positive square, the kernel of `ξ` has positive index
one less than a reflexive nondegenerate form and keeps its negative index. -/
theorem sigPos_sigNeg_restrict_ker_of_pos (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : 0 < b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ)) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap := by
  rw [ker_eq_orthogonal_span_toDual_symm hb ξ]
  exact sigPos_sigNeg_restrict_orthogonal_span_of_pos hr hxx

include hb in
/-- **Null normal.** If `ξ ≠ 0` and `ξ^♯` is null, the kernel of `ξ` has both indices one less
than a symmetric nondegenerate form. These are also the indices of the quotient of the kernel by
its radical `K ξ^♯` (`QuadraticForm.sigPos_lift_radical`,
`QuadraticForm.sigNeg_lift_radical`). -/
theorem sigPos_sigNeg_restrict_ker_of_null (hs : b.IsSymm) {ξ : Module.Dual K V} (hξ : ξ ≠ 0)
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) = 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  have hx0 : (b.toDual hb).symm ξ ≠ 0 := by simpa using hξ
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hpq := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (hb.toQuadraticMap (isSymm_iff_flip.mp hs))
  have hkerdim := Module.Dual.finrank_ker_add_one_of_ne_zero hξ
  have hlp := QuadraticForm.sigPos_le_sigPos_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hln := QuadraticForm.sigNeg_le_sigNeg_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (b.restrict (LinearMap.ker ξ)).toQuadraticMap)
  rw [BilinForm.radical_toQuadraticMap _ (hs.restrict _)] at hsum
  have hrad : finrank K (LinearMap.ker (b.restrict (LinearMap.ker ξ))) = 1 := by
    rw [← Submodule.finrank_map_subtype_eq, map_subtype_ker_restrict_ker_eq_span hb hs.isRefl hxx,
      finrank_span_singleton hx0]
  have heq : (b.restrict (LinearMap.ker ξ)).toQuadraticMap =
      b.toQuadraticMap.restrict (LinearMap.ker ξ) := by
    ext
    simp
  rw [heq] at hsum ⊢
  omega

end Covector

section Hyperplane

variable [FiniteDimensional K V] {W : Submodule K V}

/-- For a nondegenerate form, the orthogonal complement of a hyperplane `W`, given by its
dimension, is a line. -/
theorem exists_orthogonal_eq_span_of_finrank_add_one (hb : b.Nondegenerate)
    (hW : finrank K W + 1 = finrank K V) : ∃ v ≠ 0, b.orthogonal W = K ∙ v := by
  have h1 : finrank K (b.orthogonal W) = 1 := by
    rw [finrank_orthogonal hb]
    omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp h1
  refine ⟨v, fun h ↦ hv (Subtype.ext h), le_antisymm (fun w hw ↦ ?_) ?_⟩
  · obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr v.property

/-- A reflexive nondegenerate form is degenerate on a hyperplane `W` exactly when the normal line
`W^⊥` is contained in `W`. -/
theorem not_restrict_nondegenerate_iff_orthogonal_le (hb : b.Nondegenerate) (hr : b.IsRefl)
    (hW : finrank K W + 1 = finrank K V) :
    ¬ (b.restrict W).Nondegenerate ↔ b.orthogonal W ≤ W := by
  obtain ⟨v, hv, hspan⟩ := exists_orthogonal_eq_span_of_finrank_add_one hb hW
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hr, hspan,
    Submodule.disjoint_span_singleton' hv, not_not, Submodule.span_singleton_le_iff_mem]

/-- A reflexive nondegenerate form is degenerate on a hyperplane `W` exactly when the normal line
`W^⊥` is spanned by a null vector. -/
theorem not_restrict_nondegenerate_iff_exists_orthogonal_eq_span (hb : b.Nondegenerate)
    (hr : b.IsRefl) (hW : finrank K W + 1 = finrank K V) :
    ¬ (b.restrict W).Nondegenerate ↔ ∃ v, b.IsNull v ∧ b.orthogonal W = K ∙ v := by
  rw [not_restrict_nondegenerate_iff_orthogonal_le hb hr hW]
  constructor
  · intro h
    obtain ⟨v, hv, hspan⟩ := exists_orthogonal_eq_span_of_finrank_add_one hb hW
    have hmem : v ∈ b.orthogonal W := hspan ▸ Submodule.mem_span_singleton_self v
    exact ⟨v, isNull_iff.mpr ⟨mem_orthogonal_iff.mp hmem v (h hmem), hv⟩, hspan⟩
  · rintro ⟨v, hv, hspan⟩
    have hvW : v ∈ b.orthogonal (b.orthogonal W) := by
      rw [hspan, mem_orthogonal_span_singleton_iff]
      exact (isNull_iff.mp hv).1
    rwa [hspan, Submodule.span_singleton_le_iff_mem, ← orthogonal_orthogonal hb hr W]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Null hyperplanes.** A symmetric nondegenerate form of indices `(p, q)` that is degenerate on
a hyperplane `W` has indices `(p − 1, q − 1)` on `W`. These are also the indices of the quotient of
`W` by the radical (`QuadraticForm.sigPos_lift_radical`, `QuadraticForm.sigNeg_lift_radical`). -/
theorem sigPos_sigNeg_restrict_of_not_nondegenerate (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hW : finrank K W + 1 = finrank K V) (hdeg : ¬ (b.restrict W).Nondegenerate) :
    sigPos (b.restrict W).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict W).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  obtain ⟨v, hv, hspan⟩ :=
    (not_restrict_nondegenerate_iff_exists_orthogonal_eq_span hb hs.isRefl hW).mp hdeg
  -- `W` is the kernel of the covector `b v`, whose sharp is `v`.
  have hsharp : (b.toDual hb).symm (b v) = v := (b.toDual hb).symm_apply_apply v
  have hker : W = LinearMap.ker (b v) := by
    rw [ker_eq_orthogonal_span_toDual_symm hb, hsharp, ← hspan, orthogonal_orthogonal hb hs.isRefl]
  rw [hker]
  refine sigPos_sigNeg_restrict_ker_of_null hb hs (fun h0 ↦ hv.ne_zero ?_) ?_
  · rw [← hsharp, h0, map_zero]
  · rw [hsharp]
    exact (isNull_iff.mp hv).1

end Hyperplane

end LinearMap.BilinForm
