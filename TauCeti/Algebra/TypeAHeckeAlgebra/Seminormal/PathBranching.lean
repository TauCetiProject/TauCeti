/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.Combinatorics.Young.StandardTableau.Separation

/-!
# Branching of the joint Jucys–Murphy projectors

The path idempotents in successive split Hecke algebras are compatible with adding a last
strand. The image of a path projector is the sum of the larger path projectors whose initial
joint additive contents agree with that path. Equivalently, multiplying an embedded projector
by a larger path projector either retains the latter or gives zero, according to this test.

`HasSameAdditiveContentPrefix` records this joint-content test. Under the quantum-integer
criterion, it preserves the old tableau cells, adds one addable cell to the shape, and
distinguishes the endpoint shapes of successors of a fixed path.

The additive contents distinguish paths even at `q² = 1`. The projector identities and
tableau reconstruction assume the quantum-integer semisimplicity criterion at the relevant
levels; they do not extend the seminormal projectors to singular specializations.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- Two paths have the same joint additive contents at every old strand.
Under the quantum-integer criterion these contents distinguish the initial path. -/
def HasSameAdditiveContentPrefix
    (q : Kˣ) (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) : Prop :=
  ∀ i : Fin n,
    additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
      (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
    additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
      (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))

/-- The defining joint-content test for an additive-content prefix. -/
theorem hasSameAdditiveContentPrefix_iff
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    HasSameAdditiveContentPrefix q t u ↔ ∀ i : Fin n,
      additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
      additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) :=
  Iff.rfl

/-- A successor path puts each old label in the same cell as the original path. -/
theorem HasSameAdditiveContentPrefix.cell_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : HasSameAdditiveContentPrefix q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin n) :
    (rowIndex t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i),
      colIndex t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
    (rowIndex u.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc),
      colIndex u.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) := by
  exact StandardYoungTableau.cell_eq_of_comp_labelContent_eq_prefix
    (additiveContent ((q : K) ^ 2))
    (fun κ hκ ↦ κ.injOn_additiveContent_cellContent_of_forall_ne_zero
      (pow_ne_zero 2 q.ne_zero) (fun d hd hdκ ↦ hn d hd (by omega)))
    t.2 u.2 (by simp) (by simp) h i

/-- Deleting the largest label of a successor path recovers the original shape. -/
theorem HasSameAdditiveContentPrefix.initialDiagram_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : HasSameAdditiveContentPrefix q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    u.2.initialDiagram
        (Fin.cast (YoungDiagram.card_ofPartition u.1).symm (Fin.last n)) =
      YoungDiagram.ofPartition t.1 := by
  apply SetLike.ext
  rintro ⟨a, b⟩
  rw [StandardYoungTableau.mem_initialDiagram]
  constructor
  · rintro ⟨j, hj, hcell⟩
    let i : Fin n := ⟨j.val, Fin.lt_def.mp hj⟩
    have hi := h.cell_eq hn i
    have heq : Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc = j := Fin.ext rfl
    rw [heq, hcell] at hi
    rw [← hi]
    exact rowIndex_colIndex_mem t.2.toTableau _
  · intro hc
    obtain ⟨i, hi, hj⟩ := exists_rowIndex_colIndex t.2.toTableau hc
    let k := Fin.cast (YoungDiagram.card_ofPartition t.1) i
    refine ⟨Fin.cast (YoungDiagram.card_ofPartition u.1).symm k.castSucc, k.isLt, ?_⟩
    exact (h.cell_eq hn k).symm.trans (by
      simpa only [k, Fin.cast_cast, Fin.cast_refl, id_eq] using Prod.ext hi hj)

/-- The endpoint shape of a successor is obtained by adding exactly one addable cell. -/
theorem HasSameAdditiveContentPrefix.exists_isAddable_addCell_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : HasSameAdditiveContentPrefix q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    ∃ c, YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c ∧
      YoungDiagram.addCell (YoungDiagram.ofPartition t.1) c = YoungDiagram.ofPartition u.1 := by
  let i := Fin.cast (YoungDiagram.card_ofPartition u.1).symm (Fin.last n)
  let c := (rowIndex u.2.toTableau i, colIndex u.2.toTableau i)
  have hc : YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c := by
    rw [← h.initialDiagram_eq hn]
    exact u.2.isAddable_initialDiagram i
  refine ⟨c, hc, ?_⟩
  rw [← h.initialDiagram_eq hn]
  exact u.2.addCell_initialDiagram_eq_of_last i (by simp [i])

/-- Successor paths of a fixed path have distinct endpoint shapes. Each endpoint shape
occurs at most once in the path-ideal induction decomposition. -/
theorem hasSameAdditiveContentPrefix_shape_injective
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Function.Injective (fun u : {u // HasSameAdditiveContentPrefix q t u} ↦ u.val.1) := by
  rintro ⟨⟨μ, U⟩, hU⟩ ⟨⟨ν, V⟩, hV⟩ hshape
  dsimp only at hshape
  subst ν
  suffices huv : U = V by cases huv; rfl
  apply StandardYoungTableau.toTableau_injective
  apply Equiv.symm_bijective.injective
  let e := finCongr (YoungDiagram.card_ofPartition μ).symm
  have hold (i : Fin n) : U.toTableau.symm (e i.castSucc) =
      V.toTableau.symm (e i.castSucc) := by
    apply Subtype.ext
    simpa only [rowIndex_def, colIndex_def, Prod.mk.eta, e, finCongr_apply] using
      (hU.cell_eq hn i).symm.trans (hV.cell_eq hn i)
  have hlast : U.toTableau.symm (e (Fin.last n)) = V.toTableau.symm (e (Fin.last n)) := by
    obtain ⟨j, hj⟩ := (e.trans V.toTableau.symm).surjective (U.toTableau.symm (e (Fin.last n)))
    obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · have heq := U.toTableau.symm.injective ((hold i).trans hj)
      exact False.elim (Fin.castSucc_ne_last i (e.injective heq))
    · exact hj.symm
  apply Equiv.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · exact hold i
  · exact hlast

variable (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
variable (hn' : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)

private theorem strandIncl_path_mul_eq_zero
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (i : Fin n)
    (h : additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) ≠
        additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))) :
    strandIncl K q n (seminormalPathIdempotent hn t) * seminormalPathIdempotent hn' u = 0 := by
  by_contra hx
  apply h
  apply smul_left_injective K hx
  calc
    _ = (strandIncl K q n (seminormalPathIdempotent hn t) *
          additiveJucysMurphy q i.castSucc) * seminormalPathIdempotent hn' u := by
      rw [← strandIncl_additiveJucysMurphy, ← map_mul,
        seminormalPathIdempotent_mul_additiveJucysMurphy, map_smul, smul_mul_assoc]
    _ = _ := by
      rw [mul_assoc, additiveJucysMurphy_mul_seminormalPathIdempotent, mul_smul_comm]

open Classical in
/-- An embedded path projector retains a larger path projector exactly when their joint
additive contents agree at every old strand. Otherwise the product is zero. -/
@[simp]
theorem strandIncl_seminormalPathIdempotent_mul
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    strandIncl K q n (seminormalPathIdempotent hn t) * seminormalPathIdempotent hn' u =
      if HasSameAdditiveContentPrefix q t u
      then seminormalPathIdempotent hn' u else 0 := by
  classical
  split_ifs with h
  · have hzero (v : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
        (hvt : v ≠ t) :
        strandIncl K q n (seminormalPathIdempotent hn v) * seminormalPathIdempotent hn' u = 0 := by
      have hne : ¬ ∀ i : Fin n,
          additiveContent ((q : K) ^ 2) (labelContent v.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition v.1).symm i)) =
          additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) := by
        intro hv
        apply hvt
        apply StandardYoungTableau.sigma_comp_labelContent_injective_of_injOn_addables
          (additiveContent ((q : K) ^ 2))
          (fun μ hμ => μ.injOn_additiveContent_cellContent_of_forall_ne_zero
            (pow_ne_zero 2 q.ne_zero) (fun d hd hdμ => hn d hd (hdμ.trans hμ)))
        exact funext fun i => (hv i).trans (h i).symm
      obtain ⟨i, hi⟩ := not_forall.mp hne
      exact strandIncl_path_mul_eq_zero hn hn' v u i hi
    have hsum := congrArg (fun x => strandIncl K q n x * seminormalPathIdempotent hn' u)
      (sum_seminormalPathIdempotent hn)
    rw [map_sum, Finset.sum_mul, map_one, one_mul] at hsum
    rw [Finset.sum_eq_single t (fun v _ hvt => hzero v hvt) (by simp)] at hsum
    exact hsum
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact strandIncl_path_mul_eq_zero hn hn' t u i hi

open Classical in
/-- Adding a last strand splits a joint Jucys–Murphy projector into the path projectors
whose first `n` additive contents are those of the original path. -/
theorem strandIncl_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    strandIncl K q n (seminormalPathIdempotent hn t) =
      ∑ u : (Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)),
        if HasSameAdditiveContentPrefix q t u
        then seminormalPathIdempotent hn' u else 0 := by
  classical
  conv_lhs => rw [← mul_one (strandIncl K q n (seminormalPathIdempotent hn t)),
    ← sum_seminormalPathIdempotent hn', Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => strandIncl_seminormalPathIdempotent_mul hn hn' t u

end TauCeti.TypeAHeckeAlgebra
