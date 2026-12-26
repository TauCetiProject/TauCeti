/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# The relative position of two complete flags

Let `V` be a vector space over a division ring `K` with bases `b` and `b'` indexed by `Fin n`, and
let `F_a = b.flag a` and `F'_c = b'.flag c` be the complete flags they span. The *relative
position* of the two flags is the permutation `w = b.flagRelativePosition b'` of `Fin n` such that
each step `F'_c ⊂ F'_(c+1)` adds the pivot `w c` relative to `F` (in the sense of
`Module.Basis.flagPivots`), so that `F'_c` lies in the Schubert cell of `w {0, …, c - 1}`.

The relative position is the complete invariant of a pair of complete flags:

* there is a basis `e` adapted to both flags in the sense that `F_a` is spanned by the `e i` with
  `i < a` and `F'_c` by the `e (w j)` with `j < c`, and `w` is the only permutation for which such
  a basis exists;
* `w` is recorded by the intersection dimensions: `dim (F_a ⊓ F'_c)` is the number of `j < c` with
  `w j < a`, the rank function of `w`, and no other permutation has the same rank function;
* two pairs of complete flags are carried to each other by a linear equivalence exactly when they
  have the same relative position, and every permutation is the relative position of some pair.

So the orbits of `GL(V)` on pairs of complete flags of `V` are indexed by the symmetric group, by
the dimensions `dim (F_a ⊓ F'_c)`. In matrix form this is the Bruhat decomposition of the general
linear group (`TauCeti.exists_mem_doubleCoset_permutationGL`); here it is proved directly from the
pivots of the subspaces `F'_c` relative to `F`.

## Main definitions

* `Module.Basis.flagRelativePosition b b'`: the relative position of the flag of `b'` with respect
  to the flag of `b`.

## Main results

* `Module.Basis.flagPivots_flag_succ_sdiff`, `Module.Basis.flagRelativePosition_apply_eq_iff`:
  `w c` is the pivot that `F'_(c+1)` adds to those of `F'_c`.
* `Module.Basis.flagPivots_flag`: the pivots of `F'_c` relative to `F` are the `w j` with `j < c`.
* `Module.Basis.finrank_flag_inf_flag`: the dimension of `F_a ⊓ F'_c` is `#{j < c | w j < a}`.
* `Module.Basis.flagRelativePosition_eq_iff_finrank`: these dimensions determine `w`.
* `Module.Basis.flagRelativePosition_eq_iff_exists_basis`: `w` is the only permutation for which a
  basis adapted to both flags exists.
* `Module.Basis.flagRelativePosition_congr`: the relative position depends only on the flags.
* `Module.Basis.flagRelativePosition_reindex`: every permutation is a relative position;
  `Module.Basis.flagRelativePosition_reindex_reindex` and
  `Module.Basis.flagRelativePosition_reindex_left` compute the relative position of any two
  reindexings of the same basis.
* `Module.Basis.flagRelativePosition_eq_iff_exists_linearEquiv`: two pairs of flags are related by
  a linear equivalence exactly when they have the same relative position.
* `Module.Basis.symm_flagRelativePosition`: exchanging the flags inverts the relative position.

## References

* W. Fulton, *Young tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), Chapter 10.
-/

public section

open Module Submodule Finset

namespace Module.Basis

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}
  (b b' : Basis (Fin n) K V)

/-- Passing from `b'.flag c.castSucc` to `b'.flag c.succ` adds exactly one pivot relative to the
flag of `b`. -/
private theorem card_flagPivots_flag_succ_sdiff (c : Fin n) :
    #(b.flagPivots (b'.flag c.succ) \ b.flagPivots (b'.flag c.castSucc)) = 1 := by
  rw [card_sdiff_of_subset (flagPivots_mono (b'.flag_mono Fin.castSucc_lt_succ.le)),
    card_flagPivots, card_flagPivots, finrank_flag, finrank_flag]
  simp

/-- The pivot that `b'.flag c.succ` adds to those of `b'.flag c.castSucc`. -/
private noncomputable def newPivot (c : Fin n) : Fin n :=
  (card_eq_one.mp (card_flagPivots_flag_succ_sdiff b b' c)).choose

private theorem sdiff_eq_singleton_newPivot (c : Fin n) :
    b.flagPivots (b'.flag c.succ) \ b.flagPivots (b'.flag c.castSucc) = {newPivot b b' c} :=
  (card_eq_one.mp (card_flagPivots_flag_succ_sdiff b b' c)).choose_spec

private theorem newPivot_mem_sdiff (c : Fin n) :
    newPivot b b' c ∈ b.flagPivots (b'.flag c.succ) \ b.flagPivots (b'.flag c.castSucc) := by
  rw [sdiff_eq_singleton_newPivot]
  exact mem_singleton_self _

/-- The pivot added at a step `c` is a pivot of every later member of the flag, while the pivot
added at a later step `d` is not a pivot of `b'.flag d.castSucc`. -/
private theorem injective_newPivot : Function.Injective (newPivot b b') :=
  .of_lt_imp_ne fun c d h he ↦ (mem_sdiff.mp (newPivot_mem_sdiff b b' d)).2 <| he ▸
    flagPivots_mono (b'.flag_mono (Fin.succ_le_castSucc_iff.mpr h))
      (mem_sdiff.mp (newPivot_mem_sdiff b b' c)).1

/-- The *relative position* of the complete flag of `b'` with respect to the complete flag of
`b`: the permutation `w` of `Fin n` such that `b'.flag c.succ` has the pivot `w c` relative to
`b.flag` in addition to those of `b'.flag c.castSucc`. Equivalently, there is a basis `e` with
`e.flag = b.flag` and `(e.reindex w.symm).flag = b'.flag`, the vectors of the second basis being
`e (w j)` (`Module.Basis.flagRelativePosition_eq_iff_exists_basis`). -/
noncomputable def flagRelativePosition : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (newPivot b b') (Finite.injective_iff_bijective.mp (injective_newPivot b b'))

/-- The defining property of the relative position: passing from `b'.flag c.castSucc` to
`b'.flag c.succ` adds exactly the pivot `b.flagRelativePosition b' c` relative to the flag of
`b`. -/
theorem flagPivots_flag_succ_sdiff (c : Fin n) :
    b.flagPivots (b'.flag c.succ) \ b.flagPivots (b'.flag c.castSucc) =
      {b.flagRelativePosition b' c} := by
  rw [flagRelativePosition, Equiv.ofBijective_apply, sdiff_eq_singleton_newPivot]

/-- The value of the relative position at `c` is the pivot of `b'.flag c.succ` relative to the flag
of `b` that is not a pivot of `b'.flag c.castSucc`. -/
theorem flagRelativePosition_apply_eq_iff {c i : Fin n} :
    b.flagRelativePosition b' c = i ↔
      i ∈ b.flagPivots (b'.flag c.succ) ∧ i ∉ b.flagPivots (b'.flag c.castSucc) := by
  rw [← mem_sdiff, flagPivots_flag_succ_sdiff, mem_singleton, eq_comm]

/-- The pivots of the members of the flag of `b'` relative to the flag of `b`: those of
`b'.flag c` are the values of `b.flagRelativePosition b'` at the indices below `c`. -/
theorem flagPivots_flag (c : Fin (n + 1)) :
    b.flagPivots (b'.flag c) =
      ({i | ((b.flagRelativePosition b').symm i).castSucc < c} : Finset (Fin n)) := by
  induction c using Fin.induction with
  | zero => simp
  | succ c ih =>
    rw [← union_sdiff_of_subset (flagPivots_mono (b'.flag_mono Fin.castSucc_lt_succ.le)),
      flagPivots_flag_succ_sdiff, ih]
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff, ← Equiv.symm_apply_eq]
    exact le_iff_lt_or_eq.symm

/-- Counting through the bijection `w`: the indices `i < a` with `w⁻¹ i < c` correspond to the
indices `j < c` with `w j < a`. -/
private theorem card_filter_symm_castSucc_lt (w : Equiv.Perm (Fin n)) (a c : Fin (n + 1)) :
    #{i ∈ ({i | (w.symm i).castSucc < c} : Finset (Fin n)) | i.castSucc < a} =
      #{j | j.castSucc < c ∧ (w j).castSucc < a} :=
  card_equiv w.symm fun i ↦ by simp

/-- **Intersection dimensions of two complete flags.** The dimension of `b.flag a ⊓ b'.flag c` is
the number of indices `j < c` with `w j < a`, for `w` the relative position of the two flags. -/
theorem finrank_flag_inf_flag (a c : Fin (n + 1)) :
    finrank K ↥(b.flag a ⊓ b'.flag c) =
      #{j | j.castSucc < c ∧ (b.flagRelativePosition b' j).castSucc < a} := by
  rw [inf_comm, finrank_inf_flag, flagPivots_flag, card_filter_symm_castSucc_lt]

/-- The relative position is the only permutation `w` such that the pivots of each `b'.flag c`
relative to `b.flag` are the `w j` with `j < c`. -/
theorem flagRelativePosition_eq_iff_flagPivots {w : Equiv.Perm (Fin n)} :
    b.flagRelativePosition b' = w ↔
      ∀ c, b.flagPivots (b'.flag c) = ({i | (w.symm i).castSucc < c} : Finset (Fin n)) := by
  refine ⟨fun h ↦ h ▸ b.flagPivots_flag b', fun h ↦ ?_⟩
  have hc (c : Fin (n + 1)) (i : Fin n) :
      ((b.flagRelativePosition b').symm i).castSucc < c ↔ (w.symm i).castSucc < c := by
    simpa using congrArg (i ∈ ·) ((b.flagPivots_flag b' c).symm.trans (h c))
  -- Comparing the two inverse permutations at `i` with the bound `c` just above either value.
  refine Equiv.symm_bijective.injective (Equiv.ext fun i ↦ le_antisymm ?_ ?_)
  · simpa using (hc (w.symm i).succ i).mpr Fin.castSucc_lt_succ
  · simpa using (hc ((b.flagRelativePosition b').symm i).succ i).mp Fin.castSucc_lt_succ

/-- **The relative position is determined by the intersection dimensions.** A permutation `w` is
the relative position of the flags of `b` and `b'` exactly when `dim (b.flag a ⊓ b'.flag c)` is
the number of indices `j < c` with `w j < a`, for all `a` and `c`. -/
theorem flagRelativePosition_eq_iff_finrank {w : Equiv.Perm (Fin n)} :
    b.flagRelativePosition b' = w ↔
      ∀ a c, finrank K ↥(b.flag a ⊓ b'.flag c) = #{j | j.castSucc < c ∧ (w j).castSucc < a} := by
  rw [flagRelativePosition_eq_iff_flagPivots, forall_comm]
  refine forall_congr' fun c ↦ ?_
  rw [flagPivots_eq_iff]
  refine forall_congr' fun a ↦ ?_
  rw [inf_comm, card_filter_symm_castSucc_lt]

/-- The relative position of two complete flags depends only on the flags, not on the bases
spanning them. -/
theorem flagRelativePosition_congr {e e' : Basis (Fin n) K V} (h : b.flag = e.flag)
    (h' : b'.flag = e'.flag) : b.flagRelativePosition b' = e.flagRelativePosition e' := by
  rw [flagRelativePosition_eq_iff_flagPivots]
  intro c
  rw [flagPivots_congr h, h', flagPivots_flag]

/-- The relative position of the flag of a reindexed basis: `b.reindex σ` spans the flag whose
`c`-th member is spanned by the `b i` with `σ i < c`, so its relative position is `σ.symm`. In
particular every permutation is the relative position of a pair of complete flags. -/
@[simp]
theorem flagRelativePosition_reindex (σ : Equiv.Perm (Fin n)) :
    b.flagRelativePosition (b.reindex σ) = σ.symm := by
  rw [flagRelativePosition_eq_iff_flagPivots]
  intro c
  ext i
  simp [flag_reindex]

/-- The relative position of the flags of two reindexings of the same basis: the flag of
`b.reindex τ` is in relative position `σ ∘ τ⁻¹` with respect to the flag of `b.reindex σ`. -/
@[simp]
theorem flagRelativePosition_reindex_reindex (σ τ : Equiv.Perm (Fin n)) :
    (b.reindex σ).flagRelativePosition (b.reindex τ) = τ.symm.trans σ := by
  rw [show b.reindex τ = (b.reindex σ).reindex (σ.symm.trans τ) from
    eq_of_apply_eq fun i ↦ by simp, flagRelativePosition_reindex]
  ext
  simp

/-- A complete flag is in relative position `1` with respect to itself. -/
@[simp]
theorem flagRelativePosition_self : b.flagRelativePosition b = 1 := by
  simpa [Equiv.Perm.one_def] using b.flagRelativePosition_reindex (Equiv.refl _)

/-- The relative position is invariant under linear equivalences. -/
@[simp]
theorem flagRelativePosition_map {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] (g : V ≃ₗ[K] V₂) :
    (b.map g).flagRelativePosition (b'.map g) = b.flagRelativePosition b' := by
  rw [flagRelativePosition_eq_iff_flagPivots]
  intro c
  rw [flag_map, flagPivots_map, flagPivots_flag]

/-- For each pair of complete flags there is a basis adapted to both: the vectors `e (w j)` with
`j < c` span `b'.flag c`, for `w` the relative position. Each `e i` is taken in
`b'.flag (w⁻¹ i).succ` with last nonzero `b`-coordinate at `i`, so that `e` is triangular with
respect to both `b` and `b'` (after reindexing by `w`). -/
private theorem exists_basis_flag_eq :
    ∃ e : Basis (Fin n) K V, e.flag = b.flag ∧
      (e.reindex (b.flagRelativePosition b').symm).flag = b'.flag := by
  set w := b.flagRelativePosition b'
  have hpiv (c : Fin n) : w c ∈ b.flagPivots (b'.flag c.succ) := by
    rw [flagPivots_flag]
    simp [w]
  choose x hxF' hxF hx using fun c ↦ mem_flagPivots.mp (hpiv c)
  let v : Fin n → V := fun i ↦ x (w.symm i)
  have hvF (i : Fin n) : v i ∈ b.flag i.succ := by simpa [v] using hxF (w.symm i)
  have hu (i : Fin n) : IsUnit (b.repr (v i) i) := Ne.isUnit (by simpa [v] using hx (w.symm i))
  have hv (i : Fin n) : v i - b.repr (v i) i • b i ∈ span K (b '' {j | id j < id i}) := by
    have h := (mem_flag_castSucc_iff_of_mem_flag_succ
      (sub_mem (hvF i) (smul_mem _ (b.repr (v i) i) (b.self_mem_flag Fin.castSucc_lt_succ)))).mpr
      (by simp)
    simpa [flag] using h
  -- A basis whose `l`-th vector lies in the `l.succ`-th member of a flag spans that flag.
  have htri {e f : Basis (Fin n) K V} (h : ∀ l, e l ∈ f.flag l.succ) : e.flag = f.flag :=
    funext <| e.flag_eq_of_triangular fun l i hli ↦
      f.mem_flag_iff_repr_eq_zero.mp (h l) i (Fin.succ_le_castSucc_iff.mpr hli)
  refine ⟨b.ofTriangular id hu hv, htri fun l ↦ ?_, htri fun l ↦ ?_⟩
  · rw [ofTriangular_apply]
    exact hvF l
  · rw [reindex_apply, Equiv.symm_symm, ofTriangular_apply]
    simpa [v] using hxF' l

/-- **Adapted bases.** A permutation `w` is the relative position of the flags of `b` and `b'`
exactly when some basis `e` spans the flag of `b` while its vectors `e (w j)`, in this order, span
the flag of `b'`. -/
theorem flagRelativePosition_eq_iff_exists_basis {w : Equiv.Perm (Fin n)} :
    b.flagRelativePosition b' = w ↔
      ∃ e : Basis (Fin n) K V, e.flag = b.flag ∧ (e.reindex w.symm).flag = b'.flag := by
  refine ⟨?_, fun ⟨e, he, he'⟩ ↦ ?_⟩
  · rintro rfl
    exact b.exists_basis_flag_eq b'
  · rw [flagRelativePosition_congr b b' he.symm he'.symm, flagRelativePosition_reindex,
      Equiv.symm_symm]

/-- **Pairs of complete flags up to linear equivalence.** Two pairs of complete flags, of `V` and
of `V₂`, are carried to each other by a linear equivalence `V ≃ₗ[K] V₂` exactly when they have
the same relative position. For `V₂ = V` the orbits of `GL(V)` on pairs of complete flags are
indexed by the permutations of `Fin n`, all of which occur (`flagRelativePosition_reindex`). -/
theorem flagRelativePosition_eq_iff_exists_linearEquiv {V₂ : Type*} [AddCommGroup V₂]
    [Module K V₂] {e e' : Basis (Fin n) K V₂} :
    b.flagRelativePosition b' = e.flagRelativePosition e' ↔
      ∃ g : V ≃ₗ[K] V₂, (∀ k, (b.flag k).map (g : V →ₗ[K] V₂) = e.flag k) ∧
        ∀ k, (b'.flag k).map (g : V →ₗ[K] V₂) = e'.flag k := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hg'⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := (b.flagRelativePosition_eq_iff_exists_basis b').mp rfl
    obtain ⟨d, hd, hd'⟩ := (e.flagRelativePosition_eq_iff_exists_basis e').mp h.symm
    set w := b.flagRelativePosition b'
    -- The linear equivalence sending the adapted basis `c` to the adapted basis `d`.
    let g := c.equiv d (Equiv.refl _)
    have hcd : c.map g = d := by simp [g]
    have hcd' : (c.reindex w.symm).map g = d.reindex w.symm :=
      eq_of_apply_eq fun i ↦ by simp [g]
    refine ⟨g, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [← hc, ← flag_map, hcd, hd]
    · rw [← hc', ← flag_map, hcd', hd']
  · rw [← flagRelativePosition_map b b' g]
    exact flagRelativePosition_congr _ _ (funext fun k ↦ by rw [flag_map, hg])
      (funext fun k ↦ by rw [flag_map, hg'])

/-- Exchanging the two flags inverts their relative position. -/
@[simp]
theorem symm_flagRelativePosition :
    (b.flagRelativePosition b').symm = b'.flagRelativePosition b := by
  obtain ⟨e, he, he'⟩ := (b.flagRelativePosition_eq_iff_exists_basis b').mp rfl
  set w := b.flagRelativePosition b'
  have h : (e.reindex w.symm).reindex w = e := eq_of_apply_eq fun i ↦ by simp
  rw [flagRelativePosition_congr b' b (e := e.reindex w.symm)
    (e' := (e.reindex w.symm).reindex w) he'.symm (by rw [h, he]), flagRelativePosition_reindex]

/-- The relative position of the flag of `b` with respect to the flag of `b.reindex σ` is `σ`. -/
@[simp]
theorem flagRelativePosition_reindex_left (σ : Equiv.Perm (Fin n)) :
    (b.reindex σ).flagRelativePosition b = σ := by
  rw [← symm_flagRelativePosition, flagRelativePosition_reindex, Equiv.symm_symm]

end Module.Basis
