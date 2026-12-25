/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.MaxwellSymbol.Evaluation
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Matrix.Rank.Domain

/-!
# Specialization of polynomial Maxwell identities

There are two ways to obtain rows at a particular covector. One can evaluate the polynomial
left kernel, or take the left kernel of the evaluated matrix. The first construction gives
a submodule of the second. For a nonzero metric diagonal over a field, in dimension at
least three the inclusion is strict exactly on the characteristic cone, including its
vertex. In two dimensions a nonradical null covector already spans its hyperplane.
Over an integral domain the corresponding ranks need not detect strict inclusions.

The comparison starts with the polynomial kernel theorem
`TauCeti.vecMul_maxwellSymbol_eq_zero_iff`. It concerns constant-coefficient identities.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial Matrix Module

variable {R K ι : Type*}

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Over a domain, in dimension at least two and for a nonzero metric diagonal,
evaluations of polynomial identities form the span of the covector, trivial at zero. -/
theorem image_eval_ker_vecMulLinear_maxwellSymbol [CommRing R] [IsDomain R]
    {ε : ι → R} (hε : ε ≠ 0) (ξ : ι → R) :
    (fun p : ι → MvPolynomial ι R ↦ eval ξ ∘ p) ''
        (LinearMap.ker (maxwellSymbol ε).vecMulLinear : Set (ι → MvPolynomial ι R)) =
      (R ∙ ξ : Set (ι → R)) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vecMulLinear_apply] at hp
    obtain ⟨w, rfl⟩ := (vecMul_maxwellSymbol_eq_zero_iff ε hε).mp hp
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨eval ξ w, ?_⟩
    funext i
    simp
  · intro hv
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    refine ⟨(C r : MvPolynomial ι R) • (X : ι → MvPolynomial ι R), ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, vecMulLinear_apply]
      exact (vecMul_maxwellSymbol_eq_zero_iff ε hε).mpr ⟨C r, rfl⟩
    · funext i
      simp

omit [Nontrivial ι] in
/-- Over a domain, at a nonradical null covector the left kernel modulo the span of
the covector has rank `n - 2`. In four dimensions over a field this gives two extra
pointwise identities modulo the evaluations of polynomial identities. -/
theorem finrank_ker_vecMulLinear_map_eval_maxwellSymbol_quotient_span_of_eval_eq_zero
    [CommRing K] [IsDomain K] (ε ξ : ι → K)
    (hq : eval ξ (waveSymbol ε) = 0) (hr : ε * ξ ≠ 0) :
    let L := LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear
    finrank K (L ⧸ (K ∙ ξ).comap L.subtype) = Fintype.card ι - 2 := by
  intro L
  have hξ : ξ ≠ 0 := fun h ↦ hr (by rw [h, mul_zero])
  have hs : finrank K ((K ∙ ξ).comap L.subtype) = 1 :=
    (Submodule.comapSubtypeEquivOfLe
      (span_le_ker_vecMulLinear_map_eval_maxwellSymbol ε ξ)).finrank_eq.trans
        ((LinearEquiv.toSpanNonzeroSingleton K _ ξ hξ).finrank_eq.symm.trans (finrank_self K))
  have hk : finrank K L = Fintype.card ι - 1 :=
    finrank_ker_vecMulLinear_map_eval_maxwellSymbol_of_eval_eq_zero ε ξ hq hr
  -- Over a non-Noetherian domain, finite rank does not imply finite generation.
  let N := (K ∙ ξ).comap L.subtype
  have hN := N.rank_quotient_add_rank
  have hlt := Cardinal.add_lt_aleph0_iff.mp
    (hN.trans_lt (L.rank_le.trans_lt (rank_lt_aleph0 K _)))
  have he := congrArg Cardinal.toNat hN
  rw [Cardinal.toNat_add hlt.1 hlt.2] at he
  change finrank K (L ⧸ N) + finrank K N = finrank K L at he
  rw [show finrank K N = 1 from hs, hk] at he
  change finrank K (L ⧸ N) = _
  omega

variable [Field K]

/-- In dimension at least two over a field, the left kernel of the evaluated matrix
is the line spanned by `ξ` exactly when `ξ` is off the cone or is a nonradical null
covector in dimension two. -/
theorem ker_vecMulLinear_map_eval_maxwellSymbol_eq_span_iff (ε ξ : ι → K) :
    LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear = K ∙ ξ ↔
      eval ξ (waveSymbol ε) ≠ 0 ∨ Fintype.card ι = 2 ∧ ε * ξ ≠ 0 := by
  by_cases hq : eval ξ (waveSymbol ε) = 0
  · have hn : 1 < Fintype.card ι := Fintype.one_lt_card
    by_cases hr : ε * ξ = 0
    · have hs : finrank K (K ∙ ξ) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({ξ} : Set (ι → K))
      have hk : finrank K (LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear) =
          Fintype.card ι := by
        rw [map_eval_maxwellSymbol_eq_zero_of_mul_eq_zero ε ξ hr,
          finrank_ker_vecMulLinear, rank_zero, Nat.sub_zero]
      simp only [hq, hr, ne_eq, not_true_eq_false, and_false, or_self, iff_false]
      intro he
      rw [he] at hk
      omega
    · have hξ : ξ ≠ 0 := fun h ↦ hr (by rw [h, mul_zero])
      have hk := finrank_ker_vecMulLinear_map_eval_maxwellSymbol_of_eval_eq_zero ε ξ hq hr
      have hs : finrank K (K ∙ ξ) = 1 := finrank_span_singleton hξ
      simp only [hq, ne_eq, not_true_eq_false, false_or, hr, not_false_eq_true, and_true]
      constructor
      · intro he
        rw [he] at hk
        omega
      · intro he
        exact (Submodule.eq_of_le_of_finrank_eq
          (span_le_ker_vecMulLinear_map_eval_maxwellSymbol ε ξ) (by omega)).symm
  · exact iff_of_true
      (ker_vecMulLinear_map_eval_maxwellSymbol_of_isUnit ε ξ (isUnit_iff_ne_zero.mpr hq))
      (Or.inl hq)

/-- **Jump of the Maxwell left kernel.** For a nonzero metric diagonal over a field in
dimension at least two, there is a pointwise identity outside the evaluated polynomial
kernel precisely at a null covector in dimension at least three or at a radical covector. -/
theorem image_eval_ker_vecMulLinear_maxwellSymbol_ssubset_iff
    {ε : ι → K} (hε : ε ≠ 0) (ξ : ι → K) :
    (fun p : ι → MvPolynomial ι K ↦ eval ξ ∘ p) ''
        (LinearMap.ker (maxwellSymbol ε).vecMulLinear : Set (ι → MvPolynomial ι K)) ⊂
      (LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear : Set (ι → K)) ↔
        eval ξ (waveSymbol ε) = 0 ∧ (2 < Fintype.card ι ∨ ε * ξ = 0) := by
  rw [image_eval_ker_vecMulLinear_maxwellSymbol hε, SetLike.coe_ssubset_coe,
    lt_iff_le_and_ne, and_iff_right (span_le_ker_vecMulLinear_map_eval_maxwellSymbol ε ξ),
    ne_comm, Ne, ker_vecMulLinear_map_eval_maxwellSymbol_eq_span_iff]
  have : 1 < Fintype.card ι := Fintype.one_lt_card
  push Not
  grind

end TauCeti
