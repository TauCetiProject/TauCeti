/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Orthogonal subspaces and null hyperplanes

Let `b` be a symmetric bilinear form on a finite-dimensional space `V` over a linearly ordered
field. Mathlib supplies `dim W + dim W^⊥ = dim V`, `(W^⊥)^⊥ = W` and, when the restriction `b|W` is
nondegenerate, `V = W ⊕ W^⊥`. This file adds the radical and the inertia indices of restrictions.

* The radical of `b|W` is `W ∩ W^⊥`.
* When `b|W` is nondegenerate, the inertia indices of `b` are the sums of those of `b|W` and
  `b|W^⊥`. This comes from the corresponding statement for a quadratic form and two complementary
  polar-orthogonal subspaces.
* Restricting to a subspace of codimension `c` lowers each inertia index by at most `c`.

For a nondegenerate `b` and a covector `ξ`, write `ξ^♯ = (b.toDual hb).symm ξ` for the vector
with `b ξ^♯ = ξ`. Then `ker ξ = (K ξ^♯)^⊥` and `(ker ξ)^⊥ = K ξ^♯`. For `ξ ≠ 0`, the restriction of
`b` to the hyperplane `ker ξ` is degenerate exactly when `ξ^♯` is null, and then its radical is the
line `K ξ^♯`. With `(p, q)` the inertia indices of `b`, a negative normal (`b ξ^♯ ξ^♯ < 0`) gives
`ker ξ` the indices `(p, q − 1)`, a positive normal `(p − 1, q)`, and a null normal
`(p − 1, q − 1)`. In the null case these are also the indices of the quotient of `ker ξ` by its
radical, by `QuadraticForm.sigPos_lift_radical`.

## Main results

* `QuadraticForm.sigPos_eq_add_of_isCompl` and `QuadraticForm.sigNeg_eq_add_of_isCompl`:
  additivity of the indices over complementary polar-orthogonal subspaces.
* `QuadraticForm.sigPos_le_sigPos_restrict_add` and `QuadraticForm.sigNeg_le_sigNeg_restrict_add`:
  restriction to a subspace of codimension `c` lowers each index by at most `c`.
* `LinearMap.BilinForm.map_subtype_ker_restrict`: the radical of `b|W` is `W ⊓ W^⊥`.
* `LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add` and
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_eq_add`: for nondegenerate `b|W`, the indices of `W`
  and `W^⊥` add.
* `LinearMap.BilinForm.ker_eq_orthogonal_span_toDual_symm` and
  `LinearMap.BilinForm.orthogonal_ker_eq_span_toDual_symm`: `ker ξ = (K ξ^♯)^⊥` and
  `(ker ξ)^⊥ = K ξ^♯`.
* `LinearMap.BilinForm.restrict_ker_nondegenerate_iff` and
  `LinearMap.BilinForm.map_subtype_ker_restrict_ker_eq_span`: `b|ker ξ` is degenerate iff `ξ^♯` is
  null, and then its radical is `K ξ^♯`.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_neg` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_pos`: the indices of a line spanned by a
  vector of negative or positive square.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_neg`,
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_pos` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_null`: the indices of `ker ξ` for a negative,
  positive or null normal.
-/

public section

open Module QuadraticMap

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Along `A × B ≃ M`, a quadratic form for which the complementary subspaces `A` and `B` are
polar-orthogonal is the orthogonal sum of its restrictions. -/
theorem equivalent_prod_restrict_of_isCompl (Q : QuadraticForm K M) {A B : Submodule K M}
    (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ c ∈ B, polar Q a c = 0) :
    ((Q.restrict A).prod (Q.restrict B)).Equivalent Q :=
  ⟨{ Submodule.prodEquivOfIsCompl A B hAB with
      map_app' := fun p ↦ by
        simp [QuadraticMap.map_add Q, horth _ p.fst.property _ p.snd.property] }⟩

variable [FiniteDimensional K M]

/-- The positive index of a quadratic form is the sum of those of its restrictions to two
complementary polar-orthogonal subspaces. -/
theorem sigPos_eq_add_of_isCompl (Q : QuadraticForm K M) {A B : Submodule K M}
    (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ c ∈ B, polar Q a c = 0) :
    sigPos Q = sigPos (Q.restrict A) + sigPos (Q.restrict B) := by
  rw [← (equivalent_prod_restrict_of_isCompl Q hAB horth).sigPos_eq, sigPos_prod]

/-- The negative index of a quadratic form is the sum of those of its restrictions to two
complementary polar-orthogonal subspaces. -/
theorem sigNeg_eq_add_of_isCompl (Q : QuadraticForm K M) {A B : Submodule K M}
    (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ c ∈ B, polar Q a c = 0) :
    sigNeg Q = sigNeg (Q.restrict A) + sigNeg (Q.restrict B) := by
  rw [← (equivalent_prod_restrict_of_isCompl Q hAB horth).sigNeg_eq, sigNeg_prod]

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace `W` lowers its positive index by at most the
codimension of `W`. -/
theorem sigPos_le_sigPos_restrict_add (Q : QuadraticForm K M) (W : Submodule K M) :
    sigPos Q ≤ sigPos (Q.restrict W) + (finrank K M - finrank K W) := by
  obtain ⟨P, hPdim, hP⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P W
  have hsup := Submodule.finrank_le (P ⊔ W)
  have hWM := Submodule.finrank_le W
  have hpos : ((Q.restrict W).restrict (P.comap W.subtype)).PosDef := fun x hx ↦
    hP ⟨(x : W), x.property⟩ fun h ↦ hx (by ext; simpa using congrArg Subtype.val h)
  have hle := le_sigPos_of_posDef (Q.restrict W) hpos
  have hfin : finrank K (P.comap W.subtype) = finrank K ↥(P ⊓ W) := by
    rw [inf_comm, ← Submodule.map_comap_subtype W P]
    exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq
  omega

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace `W` lowers its negative index by at most the
codimension of `W`. -/
theorem sigNeg_le_sigNeg_restrict_add (Q : QuadraticForm K M) (W : Submodule K M) :
    sigNeg Q ≤ sigNeg (Q.restrict W) + (finrank K M - finrank K W) := by
  have h := sigPos_le_sigPos_restrict_add (-Q) W
  rwa [sigPos_neg, show (-Q).restrict W = -Q.restrict W from rfl, sigPos_neg] at h

end QuadraticForm

namespace LinearMap.BilinForm

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : LinearMap.BilinForm R M}

/-- The radical of the restriction of a reflexive form to `W` is `W ⊓ W^⊥`. -/
theorem map_subtype_ker_restrict (hb : b.IsRefl) (W : Submodule R M) :
    (LinearMap.ker (b.restrict W)).map W.subtype = W ⊓ b.orthogonal W := by
  refine le_antisymm ?_ (inf_orthogonal_self_le_ker_restrict hb)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.property, fun w hw ↦ hb _ _ ?_⟩
  simpa using congr($hx ⟨w, hw⟩)

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : LinearMap.BilinForm K V}

section Index

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V]

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] in
private theorem polar_toQuadraticMap_eq_zero (hb : b.IsSymm) {W : Submodule K V} :
    ∀ a ∈ W, ∀ c ∈ b.orthogonal W, polar b.toQuadraticMap a c = 0 := fun a ha c hc ↦ by
  have hac : b a c = 0 := hc a ha
  rw [BilinMap.polar_toQuadraticMap, hac, ← hb.eq, hac, add_zero]

/-- For a symmetric form whose restriction to `W` is nondegenerate, the positive indices of `W`
and of `W^⊥` add up to that of the whole space. -/
theorem sigPos_toQuadraticMap_eq_add (hb : b.IsSymm) {W : Submodule K V}
    (hW : (b.restrict W).Nondegenerate) :
    sigPos b.toQuadraticMap = sigPos (b.restrict W).toQuadraticMap +
      sigPos (b.restrict (b.orthogonal W)).toQuadraticMap :=
  QuadraticForm.sigPos_eq_add_of_isCompl _
    (b.isCompl_orthogonal_of_restrict_nondegenerate hb.isRefl hW)
    (polar_toQuadraticMap_eq_zero hb)

/-- For a symmetric form whose restriction to `W` is nondegenerate, the negative indices of `W`
and of `W^⊥` add up to that of the whole space. -/
theorem sigNeg_toQuadraticMap_eq_add (hb : b.IsSymm) {W : Submodule K V}
    (hW : (b.restrict W).Nondegenerate) :
    sigNeg b.toQuadraticMap = sigNeg (b.restrict W).toQuadraticMap +
      sigNeg (b.restrict (b.orthogonal W)).toQuadraticMap :=
  QuadraticForm.sigNeg_eq_add_of_isCompl _
    (b.isCompl_orthogonal_of_restrict_nondegenerate hb.isRefl hW)
    (polar_toQuadraticMap_eq_zero hb)

omit [FiniteDimensional K V] in
/-- On the line spanned by a vector of negative square, the positive index vanishes and the
negative index is one. -/
theorem sigPos_sigNeg_restrict_span_of_neg {x : V} (hx : b x x < 0) :
    sigPos (b.restrict (K ∙ x)).toQuadraticMap = 0 ∧
      sigNeg (b.restrict (K ∙ x)).toQuadraticMap = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hrank : finrank K (K ∙ x) = 1 := finrank_span_singleton hx0
  refine ⟨(QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [BilinMap.toQuadraticMap_apply, restrict_apply, domRestrict_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hx.le
  · refine le_antisymm ?_ ?_
    · rw [← sigPos_neg]
      exact (sigPos_le_finrank _).trans hrank.le
    · have hneg : ((-(b.restrict (K ∙ x)).toQuadraticMap).restrict ⊤).PosDef :=
          fun ⟨⟨z, hz⟩, _⟩ hy ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hc : c ≠ 0 := by
          rintro rfl
          exact hy (by ext; simp)
        simp only [QuadraticMap.restrict_apply, _root_.neg_apply, BilinMap.toQuadraticMap_apply,
          restrict_apply, map_smul, domRestrict_apply, LinearMap.smul_apply, smul_eq_mul,
          Left.neg_pos_iff, ← mul_assoc]
        exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) hx
      have := le_sigPos_of_posDef _ hneg
      rwa [finrank_top, hrank, sigPos_neg] at this

omit [FiniteDimensional K V] in
/-- On the line spanned by a vector of positive square, the positive index is one and the
negative index vanishes. -/
theorem sigPos_sigNeg_restrict_span_of_pos {x : V} (hx : 0 < b x x) :
    sigPos (b.restrict (K ∙ x)).toQuadraticMap = 1 ∧
      sigNeg (b.restrict (K ∙ x)).toQuadraticMap = 0 := by
  have hneg : ((-b).restrict (K ∙ x)).toQuadraticMap = -(b.restrict (K ∙ x)).toQuadraticMap := by
    ext
    simp
  have h := sigPos_sigNeg_restrict_span_of_neg (b := -b) (x := x) (by simpa using hx)
  rwa [hneg, sigPos_neg, sigNeg_neg, and_comm] at h

end Index

section Covector

variable [FiniteDimensional K V] (hb : b.Nondegenerate)

include hb in
/-- The kernel of a covector `ξ` is the orthogonal complement of `ξ^♯`. -/
theorem ker_eq_orthogonal_span_toDual_symm (ξ : Module.Dual K V) :
    LinearMap.ker ξ = b.orthogonal (K ∙ (b.toDual hb).symm ξ) := by
  ext y
  simp only [LinearMap.mem_ker, mem_orthogonal_iff, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff, map_smul, LinearMap.smul_apply,
    apply_toDual_symm_apply, smul_eq_mul]
  exact ⟨fun h c ↦ by simp [h], fun h ↦ by simpa using h 1⟩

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
  rw [map_subtype_ker_restrict hr, orthogonal_ker_eq_span_toDual_symm hb hr, inf_eq_right,
    Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    ← apply_toDual_symm_apply (hB := hb) ξ]
  exact hxx

variable [LinearOrder K] [IsStrictOrderedRing K]

include hb in
/-- **Negative unit normal.** If `ξ^♯` has negative square, the kernel of `ξ` keeps the positive
index of a symmetric nondegenerate form and has negative index one less. -/
theorem sigPos_sigNeg_restrict_ker_of_neg (hs : b.IsSymm) {ξ : Module.Dual K V}
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) < 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  set x := (b.toDual hb).symm ξ
  have hW : (b.restrict (K ∙ x)).Nondegenerate :=
    b.nondegenerate_restrict_of_disjoint_orthogonal hs.isRefl
      (disjoint_iff.mpr (span_singleton_inf_orthogonal_eq_bot hxx.ne))
  have hker : b.orthogonal (K ∙ x) = LinearMap.ker ξ :=
    (ker_eq_orthogonal_span_toDual_symm hb ξ).symm
  have hp := sigPos_toQuadraticMap_eq_add hs hW
  have hn := sigNeg_toQuadraticMap_eq_add hs hW
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_neg hxx
  rw [hker] at hp hn
  omega

include hb in
/-- **Positive unit normal.** If `ξ^♯` has positive square, the kernel of `ξ` has positive index
one less than a symmetric nondegenerate form and keeps its negative index. -/
theorem sigPos_sigNeg_restrict_ker_of_pos (hs : b.IsSymm) {ξ : Module.Dual K V}
    (hxx : 0 < b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ)) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap := by
  set x := (b.toDual hb).symm ξ
  have hW : (b.restrict (K ∙ x)).Nondegenerate :=
    b.nondegenerate_restrict_of_disjoint_orthogonal hs.isRefl
      (disjoint_iff.mpr (span_singleton_inf_orthogonal_eq_bot hxx.ne'))
  have hker : b.orthogonal (K ∙ x) = LinearMap.ker ξ :=
    (ker_eq_orthogonal_span_toDual_symm hb ξ).symm
  have hp := sigPos_toQuadraticMap_eq_add hs hW
  have hn := sigNeg_toQuadraticMap_eq_add hs hW
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_pos hxx
  rw [hker] at hp hn
  omega

include hb in
/-- **Null normal.** If `ξ ≠ 0` and `ξ^♯` is null, the kernel of `ξ` has both indices one less
than a symmetric nondegenerate form. These are also the indices of the quotient of the kernel by
its radical `K ξ^♯` (`QuadraticForm.sigPos_lift_radical`). -/
theorem sigPos_sigNeg_restrict_ker_of_null (hs : b.IsSymm) {ξ : Module.Dual K V} (hξ : ξ ≠ 0)
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) = 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  have hx0 : (b.toDual hb).symm ξ ≠ 0 := by simpa using hξ
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hpq := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (hb.toQuadraticMap (isSymm_iff_flip.mp hs))
  have hkerdim : finrank K (LinearMap.ker ξ) + 1 = finrank K V := by
    have h1 := finrank_orthogonal hb (K ∙ (b.toDual hb).symm ξ)
    have h2 := finrank_span_singleton (K := K) hx0
    have h3 := Submodule.finrank_le (K ∙ (b.toDual hb).symm ξ)
    rw [← ker_eq_orthogonal_span_toDual_symm hb ξ] at h1
    omega
  have hlp := QuadraticForm.sigPos_le_sigPos_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hln := QuadraticForm.sigNeg_le_sigNeg_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (b.restrict (LinearMap.ker ξ)).toQuadraticMap)
  rw [BilinForm.radical_toQuadraticMap _ (hs.restrict _)] at hsum
  have hrad : finrank K (LinearMap.ker (b.restrict (LinearMap.ker ξ))) = 1 := by
    rw [(Submodule.equivMapOfInjective _ (LinearMap.ker ξ).injective_subtype _).finrank_eq,
      map_subtype_ker_restrict_ker_eq_span hb hs.isRefl hxx, finrank_span_singleton hx0]
  have heq : (b.restrict (LinearMap.ker ξ)).toQuadraticMap =
      b.toQuadraticMap.restrict (LinearMap.ker ξ) := by
    ext
    simp
  rw [heq] at hsum ⊢
  omega

end Covector

end LinearMap.BilinForm
