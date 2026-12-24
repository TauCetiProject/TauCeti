/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.TruncatedCube.Basic
public import TauCeti.Data.SignType.Specializes
import TauCeti.Data.SignType.Basic

/-!
# The faces of the truncated cube are labelled by the breaks

The compactified unstable cell of the origin for the Euclidean quartic on `ι → ℝ`
(`TauCeti.quarticCompactifiedCell`) consists of the half-trajectories from the origin, with the
broken ones. The truncation map identifies it with the truncated cube
(`TauCeti.quarticCompactifiedCellHomeomorphTruncatedCube`). This file describes the faces of
codimension one on both sides and matches them.

**The faces.** The critical points of the quartic are the sign vectors `r : ι → SignType`. A point
`(y, D)` of the compactified cell is broken at `r ≠ 0` when the coordinates `i` with `r i ≠ 0` have
arrived at `r i`, infinitely earlier than the other coordinates. These points form the face
`TauCeti.quarticCellFace r`. Under the truncation map it corresponds to the face
`∑ i, r i * a i = k (2 n - k)` of the truncated cube, where `k` is the number of nonzero coordinates
of `r` and `n = #ι` (`TauCeti.quarticTruncationMap_mem_truncatedCubeFace_iff`,
`TauCeti.image_quarticTruncationMap_quarticCellFace`).

**Each face is a product.** The face of `r` is homeomorphic to the product of the extended
separation matrices of the coordinates in the support of `r`, which form the compactified space of
trajectories from the origin to `r` (`TauCeti.Analysis.Calculus.Morse.Quartic.Compactification`),
with the compactified unstable cell of `r`, which is the compactified cell of the quartic on the
zero coordinates of `r` (`TauCeti.quarticCellFaceHomeomorph`).

**Flags.** The sign vectors `r ≠ 0` at which a point is broken form a chain for the specialization
order `TauCeti.SignSpecializes`
(`TauCeti.signSpecializes_or_signSpecializes_of_mem_quarticCellFace`), and every chain of nonzero
sign vectors is the exact set of breaks of some point
(`TauCeti.exists_forall_mem_quarticCellFace_iff`). So a family of faces has a common point exactly
when its labels form a chain, and distinct chains give distinct intersections of faces. The chains
are counted in `TauCeti.Analysis.Calculus.Morse.Quartic.Faces`. The union of the faces with `r ≠ 0`
is the part of the compactified cell over the boundary of the cube
(`TauCeti.exists_mem_quarticCellFace_iff`).

**Dimension three.** The `26` nonzero sign vectors on three coordinates label `6 + 12 + 8` faces.

* If `r` has one nonzero coordinate, a point is the only separation matrix on its support, and the
  face is a copy of the compactified cell in the plane, an octagon
  (`TauCeti.mem_truncatedCube_fin_two_iff`).
* If `r` has two nonzero coordinates, the face is the product of the segment `[-∞, ∞]`
  (`TauCeti.isSeparationMatrixHomeomorphEReal`) with the compactified cell on the line, a
  quadrilateral.
* If `r` has three nonzero coordinates, the face is the space of separation matrices on three
  coordinates, a hexagon (`TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`).

This file does not orient the faces.

## Main definitions

* `TauCeti.quarticCellFace r`: the points of the compactified cell broken at `r`.
* `TauCeti.truncatedCubeFace r`: the corresponding face of the truncated cube.
* `TauCeti.quarticCellFaceHomeomorph r`: the face of `r` as a product.

## Main results

* `TauCeti.quarticTruncationMap_mem_truncatedCubeFace_iff`: the truncation map respects the labels.
* `TauCeti.exists_forall_mem_quarticCellFace_iff`: every chain is the set of breaks of a point.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (compactified unstable manifolds, whose strata are products
  of trajectory spaces with an unstable manifold).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713 (compactified half-trajectory
  spaces with their broken ends).
-/

public section

noncomputable section

open Finset Topology

namespace TauCeti

variable {ι : Type*}

/-! ### The faces of the compactified cell -/

/-- The **face of the compactified cell** at the critical point `r`: the points `(y, D)` whose
coordinates `i` with `r i ≠ 0` have arrived at `r i`, infinitely earlier than the others. These are
the half-trajectories from the origin which are broken at `r`. For `r = 0` it is the whole
cell. -/
def quarticCellFace (r : ι → SignType) : Set ((ι → ℝ) × (ι → ι → EReal)) :=
  {x ∈ quarticCompactifiedCell ι | ∀ i, r i ≠ 0 → x.1 i = r i ∧ ∀ j, r j = 0 → x.2 i j = ⊤}

theorem mem_quarticCellFace_iff {r : ι → SignType} {x : (ι → ℝ) × (ι → ι → EReal)} :
    x ∈ quarticCellFace r ↔ x ∈ quarticCompactifiedCell ι ∧
      ∀ i, r i ≠ 0 → x.1 i = r i ∧ ∀ j, r j = 0 → x.2 i j = ⊤ :=
  Iff.rfl

theorem quarticCellFace_subset (r : ι → SignType) :
    quarticCellFace r ⊆ quarticCompactifiedCell ι :=
  fun _ hx ↦ hx.1

@[simp]
theorem quarticCellFace_zero :
    quarticCellFace (0 : ι → SignType) = quarticCompactifiedCell ι := by
  ext x
  simp [mem_quarticCellFace_iff]

theorem isClosed_quarticCellFace (r : ι → SignType) : IsClosed (quarticCellFace r) := by
  simp only [quarticCellFace, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_mem_eq]
  refine (isClosed_quarticCompactifiedCell ι).inter <| isClosed_iInter fun i ↦
    isClosed_iInter fun _ ↦ (isClosed_eq (by fun_prop) continuous_const).inter <|
      isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

theorem isCompact_quarticCellFace (r : ι → SignType) : IsCompact (quarticCellFace r) :=
  isCompact_quarticCompactifiedCell.of_isClosed_subset (isClosed_quarticCellFace r)
    (quarticCellFace_subset r)

private theorem abs_coe_signType_of_ne_zero {s : SignType} (h : s ≠ 0) : |(s : ℝ)| = 1 := by
  cases s <;> simp_all

/-- **The boundary of the compactified cell is the union of its faces.** A point of the compactified
cell lies over the boundary of the cube exactly when it lies in the face of some critical point
`r ≠ 0`. -/
theorem exists_mem_quarticCellFace_iff [Finite ι] {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) :
    (∃ r ≠ 0, x ∈ quarticCellFace r) ↔ ∃ i, |x.1 i| = 1 := by
  classical
  refine ⟨fun ⟨r, hr, hxr⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    exact ⟨i, by rw [(hxr.2 i hi).1, abs_coe_signType_of_ne_zero hi]⟩
  · obtain ⟨S, ⟨j, hj⟩, hS⟩ := exists_finset_nonempty_forall_eq_top hx hi
    have hne {i : ι} (hi : i ∈ S) : SignType.sign (x.1 i) ≠ 0 :=
      sign_ne_zero.2 (abs_ne_zero.1 ((hS i hi).1.trans_ne one_ne_zero))
    have hr (i : ι) : (if i ∈ S then SignType.sign (x.1 i) else 0) ≠ 0 ↔ i ∈ S := by
      by_cases h : i ∈ S <;> simp [h, hne]
    refine ⟨fun i ↦ if i ∈ S then SignType.sign (x.1 i) else 0,
      Function.ne_iff.2 ⟨j, (hr j).2 hj⟩, hx, fun i hi ↦ ?_⟩
    rw [hr] at hi
    refine ⟨?_, fun k hk ↦ (hS i hi).2 k fun h ↦ (hr k).2 h hk⟩
    simp only [ite_eq_left hi]
    conv_lhs => rw [← sign_mul_abs (x.1 i), (hS i hi).1, mul_one]

/-- **The faces through a point form a chain.** Two critical points at which a half-trajectory
breaks are comparable: one is obtained from the other by replacing zero coordinates by `±1`. -/
theorem signSpecializes_or_signSpecializes_of_mem_quarticCellFace {r r' : ι → SignType}
    {x : (ι → ℝ) × (ι → ι → EReal)} (hr : x ∈ quarticCellFace r) (hr' : x ∈ quarticCellFace r') :
    SignSpecializes r r' ∨ SignSpecializes r' r := by
  -- Otherwise a coordinate `i` of `r` and a coordinate `j` of `r'` have each arrived infinitely
  -- earlier than the other.
  simp only [signSpecializes_iff]
  by_contra! ⟨⟨i, hi, hii'⟩, j, hj, hjj'⟩
  have hinj : Function.Injective ((↑) : SignType → ℝ) := SignType.coe_injective
  have hi' : r' i = 0 := by
    by_contra h
    exact hii' (hinj ((hr.2 i hi).1.symm.trans (hr'.2 i h).1))
  have hj' : r j = 0 := by
    by_contra h
    exact hjj' (hinj ((hr'.2 j hj).1.symm.trans (hr.2 j h).1))
  have h := (hr.2 i hi).2 j hj'
  have h' := (hr'.2 j hj).2 i hi'
  rw [(isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hr.1).apply_swap i j, h] at h'
  simp at h'

/-! ### Every chain of critical points occurs -/

section Chain

variable [Finite ι] {s : Set (ι → SignType)}

/-- The number of members of `s` in which the coordinate `i` is nonzero. -/
private def chainRank (s : Set (ι → SignType)) (i : ι) : ℕ := {r ∈ s | r i ≠ 0}.ncard

/-- In a chain, a coordinate of a member has larger rank than one off its support. -/
private theorem chainRank_lt (hs : IsChain SignSpecializes s) {r : ι → SignType} (hr : r ∈ s)
    {i j : ι} (hi : r i ≠ 0) (hj : r j = 0) : chainRank s j < chainRank s i := by
  refine Set.ncard_lt_ncard ⟨fun r' hr' ↦ ⟨hr'.1, ?_⟩, fun hsub ↦ (hsub ⟨hr, hi⟩).2 hj⟩
    (Set.toFinite _)
  rcases eq_or_ne r r' with rfl | hne
  · exact hi
  rcases hs hr hr'.1 hne with h | h
  · exact h.apply_eq hi ▸ hi
  · exact absurd (h.apply_eq hr'.2 ▸ hj) hr'.2

omit [Finite ι] in
/-- The sign vector which all members of a chain specialize to. -/
private theorem exists_forall_signSpecializes (hs : IsChain SignSpecializes s) :
    ∃ σ : ι → SignType, (∀ r ∈ s, SignSpecializes r σ) ∧ ∀ i, σ i ≠ 0 ↔ ∃ r ∈ s, r i ≠ 0 := by
  classical
  let σ : ι → SignType := fun i ↦ if h : ∃ r ∈ s, r i ≠ 0 then h.choose i else 0
  have hσ {r : ι → SignType} (hr : r ∈ s) {i : ι} (hi : r i ≠ 0) : σ i = r i := by
    have h : ∃ r ∈ s, r i ≠ 0 := ⟨r, hr, hi⟩
    have hi' : σ i = h.choose i := dite_eq_left h
    rw [hi']
    rcases eq_or_ne h.choose r with heq | hne
    · rw [heq]
    rcases hs h.choose_spec.1 hr hne with h' | h'
    · exact (h'.apply_eq h.choose_spec.2).symm
    · exact h'.apply_eq hi
  refine ⟨σ, fun r hr ↦ signSpecializes_iff.2 fun i ↦ ?_, fun i ↦ ⟨fun hi ↦ ?_, ?_⟩⟩
  · exact or_iff_not_imp_left.2 fun hi ↦ (hσ hr hi).symm
  · by_contra h
    exact hi (dite_eq_right h)
  · rintro ⟨r, hr, hi⟩
    rwa [hσ hr hi]

/-- The matrix of a rank function: a coordinate of larger rank is infinitely far ahead. -/
private def rankMatrix (ρ : ι → ℕ) (i j : ι) : EReal :=
  if ρ j < ρ i then ⊤ else if ρ i < ρ j then ⊥ else 0

omit [Finite ι] in
private theorem rankMatrix_eq_top_iff {ρ : ι → ℕ} {i j : ι} :
    rankMatrix ρ i j = ⊤ ↔ ρ j < ρ i := by
  unfold rankMatrix
  split_ifs <;> simp_all

omit [Finite ι] in
private theorem isSeparationMatrix_rankMatrix (ρ : ι → ℕ) : IsSeparationMatrix (rankMatrix ρ) where
  apply_swap i j := by
    unfold rankMatrix
    split_ifs <;> first | omega | simp
  apply_add i j k h₁ h₂ := by
    unfold rankMatrix at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ <;> first | omega | simp_all

/-- For a chain `s` whose members specialize to `σ`, with no unnecessary nonzero coordinates in `σ`,
the point `σ` with the matrix of the ranks of the coordinates lies in the compactified cell. -/
private theorem coe_rankMatrix_mem_quarticCompactifiedCell (hs : IsChain SignSpecializes s)
    {σ : ι → SignType} (hσ₀ : ∀ i, σ i ≠ 0 ↔ ∃ r ∈ s, r i ≠ 0) :
    ((fun i ↦ (σ i : ℝ)), rankMatrix (chainRank s)) ∈ quarticCompactifiedCell ι := by
  have hrank {i : ι} (hi : σ i = 0) (j : ι) : chainRank s i ≤ chainRank s j := by
    have : {r ∈ s | r i ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun r hr ↦
      (hσ₀ i).2 ⟨r, hr⟩ hi
    simp [chainRank, this]
  have hrank' {i j : ι} (hi : σ i = 0) (hj : σ j ≠ 0) : chainRank s i < chainRank s j := by
    obtain ⟨r, hr, hrj⟩ := (hσ₀ j).1 hj
    refine chainRank_lt hs hr hrj ?_
    by_contra h
    exact (hσ₀ i).2 ⟨r, hr, h⟩ hi
  have hone (i : ι) : |(σ i : ℝ)| = 1 ↔ σ i ≠ 0 :=
    ⟨fun h h₀ ↦ by simp [h₀] at h, abs_coe_signType_of_ne_zero⟩
  refine mem_quarticCompactifiedCell_iff.2 ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i j hij ↦ ?_,
    (isSeparationMatrix_rankMatrix _).comp _⟩
  · cases h : σ i <;> simp [h]
  · cases h : σ i <;> simp [h]
  · simp only [hone, not_not, ne_eq] at hij
    by_cases hi : σ i = 0 <;> by_cases hj : σ j = 0
    · have := (hrank hi j).antisymm (hrank hj i)
      simp [rankMatrix, this, hi, hj]
    · simp [rankMatrix, hrank' hi hj, (hrank' hi hj).not_gt, hi,
        quarticCellTimeEReal_of_abs_eq_one ((hone j).2 hj)]
    · rw [quarticCellTimeEReal_of_abs_eq_one ((hone i).2 hi), hj, SignType.coe_zero,
        quarticCellTimeEReal_of_abs_ne_one (by simp), EReal.top_sub_coe, rankMatrix_eq_top_iff]
      exact hrank' hj hi
    · tauto

/-- A nonempty set of coordinates which is separated from its complement by the ranks of a chain `s`
is the support of a member of `s`. -/
private theorem exists_mem_forall_ne_zero_iff (hs : IsChain SignSpecializes s) {T : Set ι}
    (hT₀ : T.Nonempty) (hT : ∀ j ∈ T, ∀ k ∉ T, chainRank s k < chainRank s j)
    (hTs : ∀ i ∈ T, ∃ r ∈ s, r i ≠ 0) : ∃ r ∈ s, ∀ j, j ∈ T ↔ r j ≠ 0 := by
  -- Let `i` have the smallest rank on `T`, and let `r` be the member of `s` with the smallest
  -- support containing `i`. Both `T` and the support are the coordinates of rank at least that
  -- of `i`.
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image T (chainRank s) (Set.toFinite _) hT₀
  obtain ⟨r, ⟨hr, hri⟩, hminr⟩ := Set.exists_min_image {r ∈ s | r i ≠ 0}
    (fun r ↦ {j | r j ≠ 0}.ncard) (Set.toFinite _) (hTs i hi)
  refine ⟨r, hr, fun j ↦ ⟨fun hj hj₀ ↦ (hmin j hj).not_gt (chainRank_lt hs hr hri hj₀),
    fun hj₀ ↦ ?_⟩⟩
  by_contra hj
  refine (hT i hi j hj).not_ge
    (Set.ncard_le_ncard (fun r' hr' ↦ ⟨hr'.1, ?_⟩) (Set.toFinite _))
  rcases eq_or_ne r r' with rfl | hne
  · exact hj₀
  rcases hs hr hr'.1 hne with h | h
  · exact h.apply_eq hj₀ ▸ hj₀
  · -- The support of `r'` is contained in that of `r`, so it is equal to it.
    have hsub : {j | r' j ≠ 0} ⊆ {j | r j ≠ 0} := fun k hk ↦ by
      rw [Set.mem_ofPred, h.apply_eq hk]
      exact hk
    exact (Set.eq_of_subset_of_ncard_le hsub (hminr r' hr') (Set.toFinite _)).symm.subset hj₀

/-- **Every chain of critical points is the set of breaks of a point.** For a chain `s` of
sign vectors there is a point of the compactified cell which lies in the face of `r ≠ 0` exactly
when `r` is a member of `s`. -/
theorem exists_forall_mem_quarticCellFace_iff (hs : IsChain SignSpecializes s) :
    ∃ x ∈ quarticCompactifiedCell ι, ∀ r ≠ 0, x ∈ quarticCellFace r ↔ r ∈ s := by
  -- The coordinates arrive in the order of the number of members of `s` in which they are nonzero.
  obtain ⟨σ, hσ, hσ₀⟩ := exists_forall_signSpecializes hs
  have hcell := coe_rankMatrix_mem_quarticCompactifiedCell hs hσ₀
  refine ⟨_, hcell, fun r hr₀ ↦ ⟨fun hr ↦ ?_, fun hr ↦ ⟨hcell, fun i hi ↦
    ⟨congrArg ((↑) : SignType → ℝ) ((hσ r hr).apply_eq hi), fun j hj ↦
      rankMatrix_eq_top_iff.2 (chainRank_lt hs hr hi hj)⟩⟩⟩⟩
  have hrσ : SignSpecializes r σ := signSpecializes_iff.2 fun i ↦
    or_iff_not_imp_left.2 fun hi ↦ (SignType.coe_injective (hr.2 i hi).1).symm
  obtain ⟨r', hr', hrr'⟩ := exists_mem_forall_ne_zero_iff hs (T := {i | r i ≠ 0})
    (Function.ne_iff.1 hr₀)
    (fun j hj k hk ↦ rankMatrix_eq_top_iff.1 ((hr.2 j hj).2 k (not_not.1 hk)))
    fun i hi ↦ (hσ₀ i).1 (hrσ.apply_eq hi ▸ hi)
  have : r = r' := funext fun j ↦ by
    by_cases hj : r j = 0
    · rw [hj, not_not.1 (mt (hrr' j).2 (not_not.2 hj))]
    · rw [← hrσ.apply_eq hj, (hσ r' hr').apply_eq ((hrr' j).1 hj)]
  exact this ▸ hr'

end Chain

/-! ### The faces are products -/

section Product

variable {r : ι → SignType}

/-- The matrix with the entries of `E` between the nonzero coordinates of `r` and those of `F`
between its zero coordinates, where the nonzero coordinates are infinitely far ahead. -/
private def faceMatrix (r : ι → SignType) (E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal)
    (F : {i // r i = 0} → {i // r i = 0} → EReal) (i j : ι) : EReal :=
  if hi : r i = 0 then if hj : r j = 0 then F ⟨i, hi⟩ ⟨j, hj⟩ else ⊥
  else if hj : r j = 0 then ⊤ else E ⟨i, hi⟩ ⟨j, hj⟩

private theorem isSeparationMatrix_faceMatrix {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal}
    {F : {i // r i = 0} → {i // r i = 0} → EReal} (hE : IsSeparationMatrix E)
    (hF : IsSeparationMatrix F) : IsSeparationMatrix (faceMatrix r E F) where
  apply_swap i j := by
    by_cases hi : r i = 0 <;> by_cases hj : r j = 0 <;> simp only [faceMatrix, hi, hj, dite_true,
      dite_false, EReal.neg_bot, EReal.neg_top]
    · exact hF.apply_swap _ _
    · exact hE.apply_swap _ _
  apply_add i j k h₁ h₂ := by
    by_cases hi : r i = 0 <;> by_cases hj : r j = 0 <;> by_cases hk : r k = 0 <;>
      simp only [faceMatrix, hi, hj, hk, dite_true, dite_false] at h₁ h₂ ⊢
    · exact hF.apply_add _ _ _ h₁ h₂
    · exact (EReal.add_bot _).symm
    · simp at h₂
    · exact (EReal.bot_add _).symm
    · exact (EReal.top_add_of_ne_bot (by simpa using h₁)).symm
    · simp at h₁
    · exact (EReal.add_top_of_ne_bot (by simpa using h₂)).symm
    · exact hE.apply_add _ _ _ h₁ h₂

/-- The coordinates of a point of the face of `r`, from those of its half-trajectory from `r`. -/
private def faceCoord (r : ι → SignType) (u : {i // r i = 0} → ℝ) (i : ι) : ℝ :=
  if hi : r i = 0 then u ⟨i, hi⟩ else r i

private theorem faceCoord_faceMatrix_mem [Finite ι]
    {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal} (hE : IsSeparationMatrix E)
    {z : ({i // r i = 0} → ℝ) × ({i // r i = 0} → {i // r i = 0} → EReal)}
    (hz : z ∈ quarticCompactifiedCell {i // r i = 0}) :
    (faceCoord r z.1, faceMatrix r E z.2) ∈ quarticCellFace r := by
  have hy (i : ι) : |faceCoord r z.1 i| ≤ 1 := by
    by_cases hi : r i = 0
    · simpa [faceCoord, hi] using abs_le_one_of_mem_quarticCompactifiedCell hz ⟨i, hi⟩
    · simp [faceCoord, hi, abs_coe_signType_of_ne_zero hi]
  refine ⟨mem_quarticCompactifiedCell_iff.2 ⟨⟨fun i ↦ (abs_le.1 (hy i)).1, fun i ↦
    (abs_le.1 (hy i)).2⟩, fun i j hij ↦ ?_, (isSeparationMatrix_faceMatrix hE
      (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hz)).comp _⟩,
    fun i hi ↦ ⟨by simp [faceCoord, hi], fun j hj ↦ by simp [faceMatrix, hi, hj]⟩⟩
  by_cases hi : r i = 0 <;> by_cases hj : r j = 0 <;>
    simp only [faceCoord, faceMatrix, hi, hj, dite_true, dite_false] at hij ⊢
  · exact apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hz hij
  · rw [quarticCellTimeEReal_of_abs_eq_one (abs_coe_signType_of_ne_zero hj), EReal.sub_top]
  · rw [quarticCellTimeEReal_of_abs_eq_one (abs_coe_signType_of_ne_zero hi),
      quarticCellTimeEReal_of_abs_ne_one (hij.resolve_left (by
        simp [abs_coe_signType_of_ne_zero hi])), EReal.top_sub_coe]
  · simp [abs_coe_signType_of_ne_zero hi, abs_coe_signType_of_ne_zero hj] at hij

/-- **Each face is the product of a compactified trajectory space with a compactified unstable
cell.** A point `(y, D)` of the face of the critical point `r` corresponds to the pair of the
extended separation matrix of the coordinates which have arrived at `r`, a point of the
compactified space of trajectories from the origin to `r`, and of the restriction of `(y, D)` to
the zero coordinates of `r`, a point of the compactified unstable cell of `r`. -/
def quarticCellFaceHomeomorph [Finite ι] (r : ι → SignType) :
    quarticCellFace r ≃ₜ
      {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal // IsSeparationMatrix E} ×
        quarticCompactifiedCell {i // r i = 0} :=
  haveI : CompactSpace (quarticCellFace r) :=
    isCompact_iff_compactSpace.1 (isCompact_quarticCellFace r)
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun x ↦ (⟨fun i j ↦ x.val.2 i j,
          (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell x.property.1).comp _⟩,
          ⟨(fun i ↦ x.val.1 i, fun i j ↦ x.val.2 i j),
            comp_mem_quarticCompactifiedCell Subtype.val x.property.1⟩)
        invFun := fun p ↦ ⟨(faceCoord r p.2.val.1, faceMatrix r p.1.val p.2.val.2),
          faceCoord_faceMatrix_mem p.1.property p.2.property⟩
        left_inv := fun x ↦ by
          refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_))
          · by_cases hi : r i = 0
            · simp [faceCoord, hi]
            · simp [faceCoord, hi, (x.property.2 i hi).1]
          · by_cases hi : r i = 0 <;> by_cases hj : r j = 0
            · simp [faceMatrix, hi, hj]
            · simp [faceMatrix, hi, hj, (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell
                x.property.1).apply_eq_bot_iff.2 ((x.property.2 j hj).2 i hi)]
            · simp [faceMatrix, hi, hj, (x.property.2 i hi).2 j hj]
            · simp [faceMatrix, hi, hj]
        right_inv := fun p ↦ by
          refine Prod.ext (Subtype.ext (funext₂ fun i j ↦ ?_)) (Subtype.ext (Prod.ext
            (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)))
          · simp [faceMatrix, i.property, j.property]
          · simp [faceCoord, i.property]
          · simp [faceMatrix, i.property, j.property] })
    (by
      refine .prodMk (.subtype_mk ?_ _) (.subtype_mk ?_ _)
      · fun_prop
      · fun_prop)

@[simp]
theorem quarticCellFaceHomeomorph_apply_fst_coe [Finite ι] (x : quarticCellFace r)
    (i j : {i // r i ≠ 0}) : (quarticCellFaceHomeomorph r x).1.val i j = x.val.2 i j :=
  (rfl)

@[simp]
theorem quarticCellFaceHomeomorph_apply_snd_coe [Finite ι] (x : quarticCellFace r) :
    (quarticCellFaceHomeomorph r x).2.val =
      ((fun i : {i // r i = 0} ↦ x.val.1 i), fun i j : {i // r i = 0} ↦ x.val.2 i j) :=
  (rfl)

end Product

/-! ### The faces of the truncated cube -/

variable [Fintype ι]

/-- The **face of the truncated cube** at the sign vector `r`, for `k` the number of nonzero
coordinates of `r`: the points `a` of the truncated cube on the supporting hyperplane
`∑ i, r i * a i = k (2 n - k)`, where `n = #ι`. -/
def truncatedCubeFace (r : ι → SignType) : Set (ι → ℝ) :=
  {a ∈ truncatedCube ι |
    ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r))}

theorem mem_truncatedCubeFace_iff {r : ι → SignType} {a : ι → ℝ} :
    a ∈ truncatedCubeFace r ↔ a ∈ truncatedCube ι ∧
      ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) :=
  Iff.rfl

theorem truncatedCubeFace_subset (r : ι → SignType) : truncatedCubeFace r ⊆ truncatedCube ι :=
  fun _ ha ↦ ha.1

private theorem coe_mul_le_abs (s : SignType) (a : ℝ) : (s : ℝ) * a ≤ |a| := by
  cases s
  · simp
  · simpa using neg_le_abs a
  · simpa using le_abs_self a

private theorem sum_coe_mul_eq_sum_signSupport (r : ι → SignType) (a : ι → ℝ) :
    ∑ i, (r i : ℝ) * a i = ∑ i ∈ signSupport r, (r i : ℝ) * a i :=
  (sum_subset (subset_univ _) fun i _ hi ↦ by
    rw [mem_signSupport, not_not] at hi
    simp [hi]).symm

/-- The hyperplane of the face of `r` supports the truncated cube. -/
theorem sum_coe_mul_le_of_mem_truncatedCube {a : ι → ℝ} (ha : a ∈ truncatedCube ι)
    (r : ι → SignType) :
    ∑ i, (r i : ℝ) * a i ≤ #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) := by
  rw [sum_coe_mul_eq_sum_signSupport]
  exact (sum_le_sum fun i _ ↦ coe_mul_le_abs _ _).trans (mem_truncatedCube_iff.1 ha _)

/-- **The truncation map respects the labels of the faces**: a point of the compactified cell is
broken at `r` exactly when its image lies on the face of the truncated cube at `r`. -/
theorem quarticTruncationMap_mem_truncatedCubeFace_iff {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) {r : ι → SignType} :
    quarticTruncationMap x ∈ truncatedCubeFace r ↔ x ∈ quarticCellFace r := by
  have ha := quarticTruncationMap_mem_truncatedCube hx
  rw [mem_truncatedCubeFace_iff, mem_quarticCellFace_iff, and_iff_right ha, and_iff_right hx,
    sum_coe_mul_eq_sum_signSupport]
  have hle : ∀ i ∈ signSupport r, (r i : ℝ) * quarticTruncationMap x i ≤
      |quarticTruncationMap x i| := fun i _ ↦ coe_mul_le_abs _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hS := (mem_truncatedCube_iff.1 ha (signSupport r)).antisymm
      (h.symm.trans_le (sum_le_sum hle))
    have hface := (sum_abs_quarticTruncationMap_eq_iff hx).1 hS
    have heq := (sum_eq_sum_iff_of_le hle).1 (h.trans hS.symm)
    intro i hi
    have hi' : i ∈ signSupport r := mem_signSupport.2 hi
    refine ⟨?_, fun j hj ↦ (hface i hi').2 j (by simp [hj])⟩
    -- The sign of `y i` is that of the coordinate `i` of the image, which is `r i`.
    have hpos : 0 < |quarticTruncationMap x i| := by
      rw [quarticTruncationMap_apply, abs_mul, (hface i hi').1, one_mul]
      exact abs_pos.2 (card_add_sum_tanh_pos hx i).ne'
    rw [← sign_mul_abs (x.1 i), (hface i hi').1, mul_one, ← sign_quarticTruncationMap hx]
    have h₁ := heq i hi'
    congr 1
    cases hr : r i
    · exact absurd hr hi
    · refine sign_neg ?_
      rw [hr] at h₁
      simp only [SignType.coe_neg_one, neg_one_mul] at h₁
      linarith
    · refine sign_pos ?_
      rw [hr] at h₁
      simp only [SignType.coe_one, one_mul] at h₁
      linarith
  · have hS : ∑ i ∈ signSupport r, |quarticTruncationMap x i| =
        #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) :=
      (sum_abs_quarticTruncationMap_eq_iff hx).2 fun i hi ↦ by
        rw [mem_signSupport] at hi
        exact ⟨by rw [(h i hi).1, abs_coe_signType_of_ne_zero hi], fun j hj ↦
          (h i hi).2 j (by simpa using hj)⟩
    rw [← hS]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_signSupport] at hi
    rw [quarticTruncationMap_apply, (h i hi).1, abs_mul, abs_of_pos (card_add_sum_tanh_pos hx i),
      abs_coe_signType_of_ne_zero hi, ← mul_assoc]
    congr 1
    cases hr : r i <;> simp_all

/-- The truncation map carries the face of the compactified cell at `r` onto the face of the
truncated cube at `r`. -/
theorem image_quarticTruncationMap_quarticCellFace (r : ι → SignType) :
    quarticTruncationMap '' quarticCellFace r = truncatedCubeFace r := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦
    (quarticTruncationMap_mem_truncatedCubeFace_iff hx.1).2 hx) fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ :=
    image_quarticTruncationMap_quarticCompactifiedCell.superset (truncatedCubeFace_subset r ha)
  exact ⟨x, (quarticTruncationMap_mem_truncatedCubeFace_iff hx).1 ha, rfl⟩

end TauCeti
