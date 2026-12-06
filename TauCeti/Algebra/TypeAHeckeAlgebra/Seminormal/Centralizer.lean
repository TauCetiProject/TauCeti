/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Tail
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Commutative relative commutants in the split Hecke tower

Under the quantum-integer criterion, the additive Jucys–Murphy algebra is its own
centralizer. The relative commutant of the prefix inclusion lies in this algebra, and
the relative commutant of the shifted-tail inclusion lies in the reversed additive
Jucys–Murphy algebra. In particular both relative commutants are commutative.

These are algebraic statements over any field satisfying the criterion, including the
allowed parameter fibres with `q² = 1`. They supply commutativity for one-box branching
and first-site spectral calculations. They do not identify the relative commutant with
the span of Young-edge projections, or extend seminormal projectors to singular fibres.

The prefix containment uses the central sum of the additive elements: its difference
with the embedded smaller sum is the last additive element. The shifted-tail result
uses diagram turnover, preserving the actual shifted generator labels.

## References

* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*,
  Selecta Math. (N.S.) 2 (1996), 581–605, Section 5.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- On a split fibre, the centralizer of the additive Jucys–Murphy elements is exactly
the algebra they generate. Thus this algebra is maximal commutative. -/
theorem centralizer_range_additiveJucysMurphy
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    Subalgebra.centralizer K (Set.range (additiveJucysMurphy (n := n) q)) =
      Algebra.adjoin K (Set.range (additiveJucysMurphy (n := n) q)) := by
  classical
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · intro x hx
    apply (mem_adjoin_range_additiveJucysMurphy_iff hn).mpr
    intro μ U V hUV
    let f : (Σ ν : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) → K :=
      Pi.single ⟨μ, U⟩ 1
    have hp : seminormalDiagonal hn f ∈
        Algebra.adjoin K (Set.range (additiveJucysMurphy (n := n) q)) := by
      rw [← seminormalDiagonal_range hn]
      exact ⟨f, rfl⟩
    have hc : Commute x (seminormalDiagonal hn f) :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute hp fun y hy =>
        (hx y hy).symm
    have hm : Commute (seminormalPiEquiv hn (seminormalDiagonal hn f) μ)
        (seminormalPiEquiv hn x μ) :=
      congrFun (hc.symm.map (seminormalPiEquiv hn).toMonoidHom).eq μ
    rw [seminormalPiEquiv_seminormalDiagonal] at hm
    exact apply_eq_zero_of_commute_diagonal hm (by simp [f, hUV.symm])
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (commute_additiveJucysMurphy j i).eq

/-- An element commuting with the preceding stage belongs to the full additive
Jucys–Murphy algebra. This holds at every split fibre, including `q² = 1`. -/
theorem centralizer_range_strandIncl_le_adjoin_additiveJucysMurphy
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0) :
    Subalgebra.centralizer K ((strandIncl K q n).range : Set (TypeAHeckeAlgebra K q (n + 1))) ≤
      Algebra.adjoin K (Set.range (additiveJucysMurphy (n := n + 1) q)) := by
  intro x hx
  rw [← centralizer_range_additiveJucysMurphy hn]
  have hcomm (y : TypeAHeckeAlgebra K q n) : Commute x (strandIncl K q n y) :=
    (hx _ ⟨y, rfl⟩).symm
  have hlast : Commute x (additiveJucysMurphy q (Fin.last n)) := by
    have hs := (commute_sum_additiveJucysMurphy x).symm
    have hp := hcomm (∑ k : Fin n, additiveJucysMurphy q k)
    rw [map_sum] at hp
    simp only [strandIncl_additiveJucysMurphy] at hp
    rw [Fin.sum_univ_castSucc] at hs
    have h := hs.sub_right hp
    simpa only [add_sub_cancel_left] using h
  rintro _ ⟨i, rfl⟩
  refine Fin.lastCases hlast.symm.eq (fun j => ?_) i
  rw [← strandIncl_additiveJucysMurphy]
  exact (hcomm _).symm.eq

/-- The one-strand prefix relative commutant is commutative on every split fibre. -/
theorem isMulCommutative_centralizer_range_strandIncl
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0) :
    IsMulCommutative (Subalgebra.centralizer K
      ((strandIncl K q n).range : Set (TypeAHeckeAlgebra K q (n + 1)))) := by
  let := Algebra.isMulCommutative_adjoin K
    (s := Set.range (additiveJucysMurphy (n := n + 1) q))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact commute_additiveJucysMurphy i j)
  exact .of_setLike_mul_comm fun _ hx _ hy => setLike_mul_comm
    (centralizer_range_strandIncl_le_adjoin_additiveJucysMurphy hn hx)
    (centralizer_range_strandIncl_le_adjoin_additiveJucysMurphy hn hy)

/-- An element commuting with the shifted tail belongs to the reversed additive
Jucys–Murphy algebra. The inclusion uses `tailIncl`, which adds a first strand. -/
theorem centralizer_range_tailIncl_le_adjoin_tailAdditiveJucysMurphy
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0) :
    Subalgebra.centralizer K ((tailIncl q n).range : Set (TypeAHeckeAlgebra K q (n + 1))) ≤
      Algebra.adjoin K (Set.range (tailAdditiveJucysMurphy (n := n + 1) q)) := by
  intro x hx
  have hx' : strandRevEquiv q (n + 1) x ∈ Subalgebra.centralizer K
      ((strandIncl K q n).range : Set (TypeAHeckeAlgebra K q (n + 1))) := by
    rintro _ ⟨y, rfl⟩
    have hc : Commute (tailIncl q n (strandRevEquiv q n y)) x := hx _ ⟨_, rfl⟩
    have h : Commute (strandRevEquiv q (n + 1) (tailIncl q n (strandRevEquiv q n y)))
        (strandRevEquiv q (n + 1) x) := hc.map (strandRevEquiv q (n + 1)).toMonoidHom
    rw [strandRevEquiv_tailIncl, strandRevEquiv_strandRevEquiv] at h
    exact h.eq
  have hm : x ∈ (Algebra.adjoin K
      (Set.range (additiveJucysMurphy (n := n + 1) q))).map
        (strandRevEquiv q (n + 1)).toAlgHom :=
    ⟨_, centralizer_range_strandIncl_le_adjoin_additiveJucysMurphy hn hx',
      strandRevEquiv_strandRevEquiv x⟩
  rw [AlgHom.map_adjoin] at hm
  refine (Algebra.adjoin_le ?_) hm
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [AlgEquiv.coe_toAlgHom, strandRevEquiv_additiveJucysMurphy]
  exact Algebra.subset_adjoin ⟨i.rev, rfl⟩

/-- The one-strand shifted-tail relative commutant is commutative on every split fibre. -/
theorem isMulCommutative_centralizer_range_tailIncl
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0) :
    IsMulCommutative (Subalgebra.centralizer K
      ((tailIncl q n).range : Set (TypeAHeckeAlgebra K q (n + 1)))) := by
  let := Algebra.isMulCommutative_adjoin K
    (s := Set.range (tailAdditiveJucysMurphy (n := n + 1) q))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact commute_tailAdditiveJucysMurphy i j)
  exact .of_setLike_mul_comm fun _ hx _ hy => setLike_mul_comm
    (centralizer_range_tailIncl_le_adjoin_tailAdditiveJucysMurphy hn hx)
    (centralizer_range_tailIncl_le_adjoin_tailAdditiveJucysMurphy hn hy)

end TauCeti.TypeAHeckeAlgebra
