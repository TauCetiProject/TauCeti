/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.UnstableCell
public import TauCeti.Data.SignType.Specializes
public import TauCeti.Topology.Compactification.SeparationMatrix.Stratum
import TauCeti.Data.SignType.Basic

/-!
# The faces of the compactified unstable cell of the quartic

The compactified unstable cell of the origin for the Euclidean quartic on `ι → ℝ`
(`TauCeti.quarticCompactifiedCell`) consists of the half-trajectories from the origin, with the
broken ones. This file describes its faces of codimension one, labelled by the critical points at
which the half-trajectories break.

**The faces.** The critical points of the quartic are the sign vectors `r : ι → SignType`. A point
`(y, D)` of the compactified cell is broken at `r ≠ 0` when the coordinates `i` with `r i ≠ 0` have
arrived at `r i`, infinitely earlier than the other coordinates. These points form the face
`TauCeti.quarticCellFace r`. The union of the faces with `r ≠ 0` is the part of the compactified
cell over the boundary of the cube (`TauCeti.exists_mem_quarticCellFace_iff`).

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
are counted in `TauCeti.Analysis.Calculus.Morse.Quartic.Faces`.

**Dimension three.** The `26` nonzero sign vectors on three coordinates label `6 + 12 + 8` faces.

* If `r` has one nonzero coordinate, the separation matrices on its support form a single point,
  and the face is a copy of the compactified cell on the other two coordinates, an octagon
  (`TauCeti.quarticCompactifiedCellHomeomorphTruncatedSquare`).
* If `r` has two nonzero coordinates, the face is the product of the segment `[-∞, ∞]`
  (`TauCeti.isSeparationMatrixHomeomorphEReal`) with the compactified cell on the line, a
  quadrilateral.
* If `r` has three nonzero coordinates, the face is the space of separation matrices on three
  coordinates, a hexagon (`TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`).

The matching faces of the omnitruncated cube are in
`TauCeti.Analysis.Calculus.Morse.Quartic.OmnitruncatedCube.Faces`. This file does not orient the
faces.

## Main definitions

* `TauCeti.quarticCellFace r`: the points of the compactified cell broken at `r`.
* `TauCeti.quarticCellFaceHomeomorph r`: the face of `r` as a product.

## Main results

* `TauCeti.exists_mem_quarticCellFace_iff`: the boundary of the compactified cell is the union of
  its faces.
* `TauCeti.signSpecializes_or_signSpecializes_of_mem_quarticCellFace`: the faces through a point
  form a chain.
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

open Topology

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

/-- **The boundary of the compactified cell is the union of its faces.** A point of the compactified
cell lies over the boundary of the cube exactly when it lies in the face of some critical point
`r ≠ 0`. -/
theorem exists_mem_quarticCellFace_iff {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) :
    (∃ r ≠ 0, x ∈ quarticCellFace r) ↔ ∃ i, |x.1 i| = 1 := by
  classical
  refine ⟨fun ⟨r, hr, hxr⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    exact ⟨i, by rw [(hxr.2 i hi).1, SignType.abs_coe_of_ne_zero hi]⟩
  -- The point is broken at the signs of the coordinates at `±1`: they have arrived infinitely
  -- earlier than the others.
  have hr (j : ι) : (if |x.1 j| = 1 then SignType.sign (x.1 j) else 0) ≠ 0 ↔ |x.1 j| = 1 := by
    by_cases h : |x.1 j| = 1
    · simpa [h] using abs_ne_zero.1 (h.trans_ne one_ne_zero)
    · simp [h]
  refine ⟨fun j ↦ if |x.1 j| = 1 then SignType.sign (x.1 j) else 0,
    Function.ne_iff.2 ⟨i, (hr i).2 hi⟩, hx, fun j hj ↦ ?_⟩
  rw [hr] at hj
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp only [ite_eq_left hj]
    conv_lhs => rw [← sign_mul_abs (x.1 j), hj, mul_one]
  · have hk : |x.1 k| ≠ 1 := fun h ↦ (hr k).2 h hk
    rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inr hk),
      quarticCellTimeEReal_of_abs_eq_one hj, quarticCellTimeEReal_of_abs_ne_one hk,
      EReal.top_sub_coe]

/-- **The faces through a point form a chain.** Two critical points at which a half-trajectory
breaks are comparable: one is obtained from the other by replacing zero coordinates by `±1`. -/
theorem signSpecializes_or_signSpecializes_of_mem_quarticCellFace {r r' : ι → SignType}
    {x : (ι → ℝ) × (ι → ι → EReal)} (hr : x ∈ quarticCellFace r) (hr' : x ∈ quarticCellFace r') :
    SignSpecializes r r' ∨ SignSpecializes r' r := by
  -- Otherwise a coordinate `i` of `r` and a coordinate `j` of `r'` have each arrived infinitely
  -- earlier than the other.
  simp only [signSpecializes_iff]
  by_contra! ⟨⟨i, hi, hii'⟩, j, hj, hjj'⟩
  have hi' : r' i = 0 := by
    by_contra h
    exact hii' (SignType.coe_inj.1 ((hr.2 i hi).1.symm.trans (hr'.2 i h).1))
  have hj' : r j = 0 := by
    by_contra h
    exact hjj' (SignType.coe_inj.1 ((hr'.2 j hj).1.symm.trans (hr.2 j h).1))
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
/-- The matrix of the ranks of a chain `s`: a coordinate of larger rank is infinitely far ahead,
and coordinates of equal rank are at separation `0`. -/
private theorem blockSeparationMatrix_chainRank_mem_separationStratum (s : Set (ι → SignType)) :
    blockSeparationMatrix (chainRank s) (fun _ ↦ separationMatrix 0) ∈
      separationStratum (chainRank s) :=
  blockSeparationMatrix_mem_separationStratum_of_mem_range fun _ ↦ Set.mem_range_self _

/-- For a chain `s` whose members specialize to `σ`, with no unnecessary nonzero coordinates in `σ`,
the point `σ` with the matrix of the ranks of the coordinates lies in the compactified cell. -/
private theorem coe_blockSeparationMatrix_chainRank_mem_quarticCompactifiedCell
    (hs : IsChain SignSpecializes s) {σ : ι → SignType} (hσ₀ : ∀ i, σ i ≠ 0 ↔ ∃ r ∈ s, r i ≠ 0) :
    ((fun i ↦ (σ i : ℝ)), blockSeparationMatrix (chainRank s) (fun _ ↦ separationMatrix 0)) ∈
      quarticCompactifiedCell ι := by
  have hrank {i : ι} (hi : σ i = 0) (j : ι) : chainRank s i ≤ chainRank s j := by
    have : {r ∈ s | r i ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun r hr ↦
      (hσ₀ i).2 ⟨r, hr⟩ hi
    simp [chainRank, this]
  have hrank' {i j : ι} (hi : σ i = 0) (hj : σ j ≠ 0) : chainRank s i < chainRank s j := by
    obtain ⟨r, hr, hrj⟩ := (hσ₀ j).1 hj
    refine chainRank_lt hs hr hrj ?_
    by_contra h
    exact (hσ₀ i).2 ⟨r, hr, h⟩ hi
  have hD := mem_separationStratum_iff.1 (blockSeparationMatrix_chainRank_mem_separationStratum s)
  refine mem_quarticCompactifiedCell_iff.2 ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i j hij ↦ ?_,
    hD.1.comp _⟩
  · cases h : σ i <;> simp [h]
  · cases h : σ i <;> simp [h]
  · simp only [SignType.abs_coe_eq_one_iff, not_not, ne_eq] at hij
    by_cases hi : σ i = 0 <;> by_cases hj : σ j = 0
    · rw [blockSeparationMatrix_apply_of_eq rfl ((hrank hi j).antisymm (hrank hj i)).symm]
      simp [separationMatrix_apply, hi, hj]
    · rw [blockSeparationMatrix_apply_of_gt (hrank' hi hj), hi, SignType.coe_zero,
        quarticCellTimeEReal_of_abs_ne_one (by simp),
        quarticCellTimeEReal_of_abs_eq_one (SignType.abs_coe_of_ne_zero hj), EReal.sub_top]
    · rw [quarticCellTimeEReal_of_abs_eq_one (SignType.abs_coe_of_ne_zero hi), hj,
        SignType.coe_zero, quarticCellTimeEReal_of_abs_ne_one (by simp), EReal.top_sub_coe,
        hD.2 i j]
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
  obtain ⟨σ, hσ, hσ₀⟩ := exists_forall_signSpecializes_of_isChain hs
  have hD := mem_separationStratum_iff.1 (blockSeparationMatrix_chainRank_mem_separationStratum s)
  have hcell := coe_blockSeparationMatrix_chainRank_mem_quarticCompactifiedCell hs hσ₀
  refine ⟨_, hcell, fun r hr₀ ↦ ⟨fun hr ↦ ?_, fun hr ↦ ⟨hcell, fun i hi ↦
    ⟨congrArg ((↑) : SignType → ℝ) ((hσ r hr).apply_eq hi), fun j hj ↦
      (hD.2 i j).2 (chainRank_lt hs hr hi hj)⟩⟩⟩⟩
  have hrσ : SignSpecializes r σ := signSpecializes_iff.2 fun i ↦
    or_iff_not_imp_left.2 fun hi ↦ (SignType.coe_inj.1 (hr.2 i hi).1).symm
  obtain ⟨r', hr', hrr'⟩ := exists_mem_forall_ne_zero_iff hs (T := {i | r i ≠ 0})
    (Function.ne_iff.1 hr₀)
    (fun j hj k hk ↦ (hD.2 j k).1 ((hr.2 j hj).2 k (not_not.1 hk)))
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

/-- The blocks of `faceMatrix`: `E` on the nonzero coordinates of `r` and `F` on its zero
coordinates. -/
private def faceBlock (r : ι → SignType) (E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal)
    (F : {i // r i = 0} → {i // r i = 0} → EReal) :
    ∀ m : Bool, {i // decide (r i ≠ 0) = m} → {i // decide (r i ≠ 0) = m} → EReal
  | true, i, j => E ⟨i, of_decide_eq_true i.property⟩ ⟨j, of_decide_eq_true j.property⟩
  | false, i, j => F ⟨i, not_not.1 (of_decide_eq_false i.property)⟩
      ⟨j, not_not.1 (of_decide_eq_false j.property)⟩

/-- The matrix with the entries of `E` between the nonzero coordinates of `r` and those of `F`
between its zero coordinates, where the nonzero coordinates are infinitely far ahead: the block
matrix of the two blocks. -/
private def faceMatrix (r : ι → SignType) (E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal)
    (F : {i // r i = 0} → {i // r i = 0} → EReal) : ι → ι → EReal :=
  blockSeparationMatrix (fun i ↦ decide (r i ≠ 0)) (faceBlock r E F)

private theorem faceMatrix_apply (E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal)
    (F : {i // r i = 0} → {i // r i = 0} → EReal) (i j : ι) :
    faceMatrix r E F i j = if hi : r i = 0 then if hj : r j = 0 then F ⟨i, hi⟩ ⟨j, hj⟩ else ⊥
      else if hj : r j = 0 then ⊤ else E ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold faceMatrix
  by_cases hi : r i = 0 <;> by_cases hj : r j = 0 <;> simp only [hi, hj, dite_true, dite_false]
  · rw [blockSeparationMatrix_apply_of_eq (m := false) (by simp [hi]) (by simp [hj]), faceBlock]
  · exact blockSeparationMatrix_apply_of_gt (by simp [hi, hj])
  · exact blockSeparationMatrix_apply_of_lt (by simp [hi, hj])
  · rw [blockSeparationMatrix_apply_of_eq (m := true) (by simp [hi]) (by simp [hj]), faceBlock]

private theorem isSeparationMatrix_faceMatrix {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal}
    {F : {i // r i = 0} → {i // r i = 0} → EReal} (hE : IsSeparationMatrix E)
    (hF : IsSeparationMatrix F) : IsSeparationMatrix (faceMatrix r E F) :=
  isSeparationMatrix_blockSeparationMatrix fun
    | true => hE.comp _
    | false => hF.comp _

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
    · simp [faceCoord, hi, SignType.abs_coe_of_ne_zero hi]
  refine ⟨mem_quarticCompactifiedCell_iff.2 ⟨⟨fun i ↦ (abs_le.1 (hy i)).1, fun i ↦
    (abs_le.1 (hy i)).2⟩, fun i j hij ↦ ?_, (isSeparationMatrix_faceMatrix hE
      (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hz)).comp _⟩,
    fun i hi ↦ ⟨by simp [faceCoord, hi], fun j hj ↦ by simp [faceMatrix_apply, hi, hj]⟩⟩
  by_cases hi : r i = 0 <;> by_cases hj : r j = 0 <;>
    simp only [faceCoord, faceMatrix_apply, hi, hj, dite_true, dite_false] at hij ⊢
  · exact apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hz hij
  · rw [quarticCellTimeEReal_of_abs_eq_one (SignType.abs_coe_of_ne_zero hj), EReal.sub_top]
  · rw [quarticCellTimeEReal_of_abs_eq_one (SignType.abs_coe_of_ne_zero hi),
      quarticCellTimeEReal_of_abs_ne_one (hij.resolve_left (by
        simp [SignType.abs_coe_of_ne_zero hi])), EReal.top_sub_coe]
  · simp [SignType.abs_coe_of_ne_zero hi, SignType.abs_coe_of_ne_zero hj] at hij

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
            · simp [faceMatrix_apply, hi, hj]
            · simp [faceMatrix_apply, hi, hj, (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell
                x.property.1).apply_eq_bot_iff.2 ((x.property.2 j hj).2 i hi)]
            · simp [faceMatrix_apply, hi, hj, (x.property.2 i hi).2 j hj]
            · simp [faceMatrix_apply, hi, hj]
        right_inv := fun p ↦ by
          refine Prod.ext (Subtype.ext (funext₂ fun i j ↦ ?_)) (Subtype.ext (Prod.ext
            (funext fun i ↦ ?_) (funext₂ fun i j ↦ ?_)))
          · simp [faceMatrix_apply, i.property, j.property]
          · simp [faceCoord, i.property]
          · simp [faceMatrix_apply, i.property, j.property] })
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

/-- The coordinates of the point of the face of `r` with a given trajectory part and cell part:
`r i` on the support of `r`, and the coordinates of the cell part off it. -/
@[simp]
theorem quarticCellFaceHomeomorph_symm_apply_coe_fst [Finite ι]
    (p : {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal // IsSeparationMatrix E} ×
      quarticCompactifiedCell {i // r i = 0}) (i : ι) :
    ((quarticCellFaceHomeomorph r).symm p).val.1 i =
      if hi : r i = 0 then p.2.val.1 ⟨i, hi⟩ else r i :=
  (rfl)

/-- The separations of the point of the face of `r` with a given trajectory part and cell part:
those of the trajectory part on the support of `r`, those of the cell part off it, and `⊤` from the
support to the other coordinates. -/
@[simp]
theorem quarticCellFaceHomeomorph_symm_apply_coe_snd [Finite ι]
    (p : {E : {i // r i ≠ 0} → {i // r i ≠ 0} → EReal // IsSeparationMatrix E} ×
      quarticCompactifiedCell {i // r i = 0}) (i j : ι) :
    ((quarticCellFaceHomeomorph r).symm p).val.2 i j =
      if hi : r i = 0 then if hj : r j = 0 then p.2.val.2 ⟨i, hi⟩ ⟨j, hj⟩ else ⊥
      else if hj : r j = 0 then ⊤ else p.1.val ⟨i, hi⟩ ⟨j, hj⟩ :=
  faceMatrix_apply _ _ i j

end Product

end TauCeti
