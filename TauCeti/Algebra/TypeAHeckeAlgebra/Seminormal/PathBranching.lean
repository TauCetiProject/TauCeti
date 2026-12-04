/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Combinatorics.Young.StandardTableau.Separation

/-!
# Branching of the joint Jucys–Murphy projectors

The path idempotents in successive split Hecke algebras are compatible with adding a last
strand. The image of a path projector is the sum of the larger path projectors whose initial
joint additive contents agree with that path. Equivalently, multiplying an embedded projector
by a larger path projector either retains the latter or gives zero, according to this test.

The additive contents distinguish paths even at `q² = 1`. All statements assume the
quantum-integer semisimplicity criterion at the relevant levels; they do not extend the
seminormal projectors to singular specializations.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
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
      if ∀ i : Fin n,
        additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
        additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))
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
        if ∀ i : Fin n,
          additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
          additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))
        then seminormalPathIdempotent hn' u else 0 := by
  classical
  conv_lhs => rw [← mul_one (strandIncl K q n (seminormalPathIdempotent hn t)),
    ← sum_seminormalPathIdempotent hn', Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => strandIncl_seminormalPathIdempotent_mul hn hn' t u

end TauCeti.TypeAHeckeAlgebra
