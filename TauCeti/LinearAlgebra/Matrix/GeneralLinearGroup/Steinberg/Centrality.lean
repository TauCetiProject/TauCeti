/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.RowColumn

/-!
# Centrality of `ker (St(R) →* GL_∞(R))`

For an associative unital ring `R`, the canonical homomorphism
`TauCeti.SteinbergGroup.toStableGL : St(R) →* GL_∞(R)` has image the stable elementary subgroup
`E_∞(R)`. This file shows that its kernel is the center of `St(R)`.

Let `e : κ ↪ ι` be an embedding of a finite index type that avoids an index `t`, such as
`Fin n ↪ Fin (n + 1)` or `Fin n ↪ ℕ`. We show that an element of `St_κ(R)` with trivial matrix maps
to the center of `St_ι(R)`. We may assume that `ι` is finite, since an element commuting with a
given generator can be tested on finitely many indices. Inside `St_ι(R)`, the image of `St_κ(R)`
normalizes the column root subgroup `P_t = ⟨x_{it}(a) | i ≠ t⟩`, the range of
`TauCeti.IndexedSteinbergGroup.colHom`, on which `toGL` is injective
(`TauCeti.IndexedSteinbergGroup.toGL_comp_colHom_injective`). Hence the image `z` of an element of
`St_κ(R)` with trivial matrix centralizes `P_t`, and by opposite-ring inverse-transpose duality
(`IndexedSteinbergGroup.transposeOp`) it also centralizes the row root subgroup
`⟨x_{tj}(b) | j ≠ t⟩`, and therefore every generator `x_{pq}(b) = ⁅x_{pt}(b), x_{tq}(1)⁆`.

Every element of `ker (St(R) →* GL_∞(R))` comes from `Stₙ(R)` for some `n`, and the inclusion
`Fin n ↪ ℕ` is not surjective, so the stable statement follows.

## Main results

* `TauCeti.IndexedSteinbergGroup.mapIndex_mem_center`: an element of `St_κ(R)` with trivial matrix
  maps to the center of `St_ι(R)`, for an embedding `κ ↪ ι` of a finite index type that is not
  surjective.
* `TauCeti.SteinbergGroup.ker_toStableGL_le_center`: `ker (toStableGL R)` lies in the center of
  `St(R)`.
* `TauCeti.SteinbergGroup.ker_toStableGL_eq_center`: `ker (toStableGL R)` is the center of
  `St(R)`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §5,
  Theorem 5.1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §5, Theorem 5.2.1.
-/

public section

noncomputable section

open Matrix Subgroup

open scoped commutatorElement

namespace TauCeti

universe u

/-! ## Elements with trivial matrix are central after adding an index -/

namespace IndexedSteinbergGroup

variable {ι κ R : Type*} [Ring R] [Finite ι] [Fintype κ] [DecidableEq κ]

/-- If the embedding of index types `e : κ ↪ ι` avoids `t` and `u ∈ St_κ(R)` maps to the identity of
`GL κ R`, then the image of `u` in `St_ι(R)` commutes with every column generator `x_{pt}(b)`. -/
private theorem commute_mapIndex_x_col (e : κ ↪ ι) {t : ι} (ht : t ∉ Set.range e)
    {u : IndexedSteinbergGroup κ R} (hu : toGL u = 1) {p : ι} (hp : p ≠ t) (b : R) :
    Commute (mapIndex e u) (x hp b) := by
  classical
  cases nonempty_fintype ι
  have hinf : (toGL (ι := ι) (R := R)).ker ⊓ (colHom (R := R) t).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hker, ⟨v, rfl⟩⟩
    have hv : v = 1 := toGL_comp_colHom_injective t (by simpa using hker)
    rw [hv, map_one, Subgroup.mem_bot]
  have hmem := inf_normalizer_le_centralizer_of_inf_eq_bot Subgroup.le_normalizer_of_normal hinf
    ⟨show mapIndex e u ∈ (toGL (ι := ι) (R := R)).ker by
      rw [MonoidHom.mem_ker, toGL_mapIndex, hu, map_one],
      range_mapIndex_le_normalizer_range_colHom e ht ⟨u, rfl⟩⟩
  exact (Subgroup.mem_centralizer_iff.mp hmem _ (x_mem_range_colHom ⟨p, hp⟩ b)).symm

/-- If the embedding of index types `e : κ ↪ ι` avoids `t` and `u ∈ St_κ(R)` maps to the identity of
`GL κ R`, then the image of `u` in `St_ι(R)` commutes with every row generator `x_{tq}(b)`. -/
private theorem commute_mapIndex_x_row (e : κ ↪ ι) {t : ι} (ht : t ∉ Set.range e)
    {u : IndexedSteinbergGroup κ R} (hu : toGL u = 1) {q : ι} (hq : q ≠ t) (b : R) :
    Commute (mapIndex e u) (x hq.symm b) := by
  classical
  have hu_op : toGL (transposeOp u) = 1 := by
    apply Units.ext
    simp [coe_toGL_transposeOp, hu]
  have h := (commute_mapIndex_x_col e ht hu_op hq (MulOpposite.op (-b))).map
    (transposeOp (ι := ι) (R := R)).symm
  rwa [← transposeOp_mapIndex, MulEquiv.symm_apply_apply, transposeOp_symm_x,
    MulOpposite.unop_op, neg_neg] at h

/-- The case of `TauCeti.IndexedSteinbergGroup.mapIndex_mem_center` of a finite index type `ι`. -/
private theorem mapIndex_mem_center_of_finite (e : κ ↪ ι) {t : ι} (ht : t ∉ Set.range e)
    {u : IndexedSteinbergGroup κ R} (hu : toGL u = 1) :
    mapIndex e u ∈ Subgroup.center (IndexedSteinbergGroup ι R) := by
  refine mem_center_iff_forall_commute_x.2 fun p q hpq b ↦ ?_
  rcases eq_or_ne p t with rfl | hp
  · exact commute_mapIndex_x_row e ht hu hpq.symm b
  rcases eq_or_ne q t with rfl | hq
  · exact commute_mapIndex_x_col e ht hu hpq b
  -- `x_{pq}(b) = ⁅x_{pt}(b), x_{tq}(1)⁆`
  have hcp := commute_mapIndex_x_col e ht hu hp b
  have hcq := commute_mapIndex_x_row e ht hu hq (1 : R)
  rw [← mul_one b, ← commutatorElement_x hp hq.symm hpq, commutatorElement_def]
  exact ((hcp.mul_right hcq).mul_right hcp.inv_right).mul_right hcq.inv_right

omit [Finite ι] in
/-- **Elements with trivial matrix become central after adding an index.** If an embedding of index
types `e : κ ↪ ι`, with `κ` finite, is not surjective, then an element of `St_κ(R)` in the kernel of
`St_κ(R) → GL κ R` maps to the center of `St_ι(R)`. -/
theorem mapIndex_mem_center (e : κ ↪ ι) (he : ¬ Function.Surjective e)
    {u : IndexedSteinbergGroup κ R} (hu : toGL u = 1) :
    mapIndex e u ∈ Subgroup.center (IndexedSteinbergGroup ι R) := by
  classical
  obtain ⟨t, ht⟩ := not_forall.1 he
  refine mem_center_iff_forall_commute_x.2 fun p q hpq b ↦ ?_
  -- Work in the Steinberg group on the finite set of indices `range e ∪ {t, p, q}`.
  let F : Finset ι := Finset.univ.map e ∪ {t, p, q}
  let e' : κ ↪ F := ⟨fun k ↦ ⟨e k, by simp [F]⟩, fun _ _ h ↦ e.injective (Subtype.mk.inj h)⟩
  -- By the definition of the local embedding `e'`.
  have he' (k : κ) : (e' k : ι) = e k := rfl
  have hcomp : e'.trans (Function.Embedding.subtype (· ∈ F)) = e := by
    ext k
    rw [Function.Embedding.trans_apply, Function.Embedding.subtype_apply, he']
  have hcenter := mapIndex_mem_center_of_finite e' (t := ⟨t, by simp [F]⟩)
    (fun ⟨k, hk⟩ ↦ ht ⟨k, by rw [← he', hk]⟩) hu
  have hpq' : (⟨p, by simp [F]⟩ : F) ≠ ⟨q, by simp [F]⟩ := fun h ↦ hpq (Subtype.mk.inj h)
  have := (mem_center_iff_forall_commute_x.1 hcenter hpq' b).map
    (mapIndex (Function.Embedding.subtype (· ∈ F)))
  simpa only [mapIndex_mapIndex, hcomp, mapIndex_x, Function.Embedding.subtype_apply] using this

end IndexedSteinbergGroup

/-! ## Centrality of `ker (toStableGL R)` -/

namespace SteinbergGroup

section Center

variable {R : Type u} [Ring R]

/-- **Milnor's centrality theorem (`K₂(R) ≤ Z(St(R))`).** The kernel of `toStableGL R` lies in the
center of `SteinbergGroup R`. -/
theorem ker_toStableGL_le_center :
    (toStableGL R).ker ≤ Subgroup.center (SteinbergGroup R) := by
  intro z hz
  obtain ⟨n, -, u, hu, rfl⟩ := exists_ofFin_of_toStableGL_eq_one (MonoidHom.mem_ker.1 hz) 0
  rw [ofFin_eq_mapIndex]
  exact IndexedSteinbergGroup.mapIndex_mem_center _
    (fun h ↦ by
      obtain ⟨i, hi⟩ := h n
      rw [Fin.valEmbedding_apply] at hi
      exact i.isLt.ne hi) hu

variable (R) in
/-- **`ker (St(R) →* GL_∞(R))` is the center of the Steinberg group `St(R)`.** The kernel is
central by `TauCeti.SteinbergGroup.ker_toStableGL_le_center`; conversely a central element of
`St(R)` maps to an element of `GL_∞(R)` commuting with the image `E_∞(R)`, whose centralizer is
trivial. -/
theorem ker_toStableGL_eq_center :
    (toStableGL R).ker = Subgroup.center (SteinbergGroup R) := by
  refine le_antisymm ker_toStableGL_le_center fun z hz ↦ ?_
  rw [MonoidHom.mem_ker, ← Subgroup.mem_bot,
    ← StableGeneralLinearGroup.centralizer_elementarySubgroup, ← range_toStableGL,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz w]

end Center

end SteinbergGroup

end TauCeti
