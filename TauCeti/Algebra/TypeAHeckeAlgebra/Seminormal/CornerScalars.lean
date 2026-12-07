/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Corner scalars in the seminormal branching commutant

On a split finite type A Hecke module, a tableau diagonal commutes with the smaller
Hecke algebra exactly when its entries are constant on each removable-corner summand.
The corner is the position of the largest label. Thus the scalar on a branching edge
can vary between edges, but cannot vary between paths ending at that edge.

The criterion is stated both for the diagonal operator on a single shape and for
`seminormalDiagonal` in the full algebra. It uses additive quantum contents and includes
the split group-algebra fibres at `q² = 1`; no division by `q² - 1` occurs.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2, for the multiplicity-free tableau branching decomposition.
* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric
  groups*, Selecta Math. (N.S.) 2 (1996), 581–605, for scalars on branching edges.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open StandardYoungTableau Function.ExtendByZero Matrix

variable {K : Type*} [Field K] {q : Kˣ} {μ : YoungDiagram}

private theorem exists_strandIncl_sends_extend_single {n : ℕ} (h : n + 1 = μ.card)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    {c : ℕ × ℕ} (hc : μ.IsCorner c) (U V : StandardYoungTableau (μ.erase c)) :
    ∃ a : TypeAHeckeAlgebra K q n,
      seminormalRep q μ (fun d hd hdμ => hn d hd (by omega))
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h (strandIncl K q n a))
        (Pi.single (extend hc U) 1) = Pi.single (extend hc V) 1 := by
  classical
  let hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0 :=
    fun d hd hdμ => hn d hd (by omega)
  have hn' (d : ℕ) (hd : 0 < d) (hdc : d ≤ (μ.erase c).card) :
      additiveContent ((q : K) ^ 2) d ≠ 0 :=
    hn d hd (by have := hc.card_erase; omega)
  obtain ⟨a, ha⟩ := seminormalRep_surjective (q := q) hn'
    (Matrix.toLinAlgEquiv' (Matrix.single V U 1))
  let a' : TypeAHeckeAlgebra K q n :=
    AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q)
      (by have := hc.card_erase; omega) a
  have hinter (v : StandardYoungTableau (μ.erase c) → K) :
      seminormalRep q μ hμ
          (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h
            (strandIncl K q n a')) (linearMap K K (extend hc) v) =
        linearMap K K (extend hc)
          (seminormalRep q (μ.erase c) (fun d hd hdc => hn' d hd hdc.le) a v) := by
    have he := LinearMap.congr_fun
      (seminormalRep_cast_strandIncl_comp_extendByZero (hμ := hμ) hc a) v
    -- Identifying the two smaller strand counts makes both casts the identity.
    have hncard : n = (μ.erase c).card := by have := hc.card_erase; omega
    subst hncard
    exact he
  refine ⟨a', ?_⟩
  rw [← linearMap_single K (extend_injective hc), hinter, ha]
  simp only [Matrix.toLinAlgEquiv'_apply, Matrix.single_mulVec_eq,
    Pi.single_eq_same, mul_one, one_smul, linearMap_single K (extend_injective hc)]

/-- A tableau diagonal commutes with the restricted seminormal action exactly when it
is scalar on each summand obtained by deleting the largest-label corner. -/
theorem commute_seminormalRep_strandIncl_diagonal_iff {n : ℕ} (h : n + 1 = μ.card)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (f : StandardYoungTableau μ → K) :
    (∀ a : TypeAHeckeAlgebra K q n,
      Commute
        (seminormalRep q μ (fun d hd hdμ => hn d hd (by omega))
          (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h
            (strandIncl K q n a)))
        (Matrix.toLinAlgEquiv' (diagonal f))) ↔
      ∀ (c : ℕ × ℕ) (hc : μ.IsCorner c)
        (U V : StandardYoungTableau (μ.erase c)), f (extend hc U) = f (extend hc V) := by
  classical
  constructor
  · intro hf c hc U V
    obtain ⟨a, ha⟩ := exists_strandIncl_sends_extend_single h hn hc U V
    have he := congrArg (fun g : Module.End K (StandardYoungTableau μ → K) =>
      g (Pi.single (extend hc U) 1) (extend hc V)) (hf a).eq
    simp only [mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply, diagonal_mulVec_single] at he
    rw [← smul_eq_mul, Pi.single_smul', map_smul, ha] at he
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Matrix.mulVec_diagonal] using he
  · intro hf a
    apply LinearMap.ext
    intro v
    obtain ⟨φ, rfl⟩ := (cornerFunEquiv (μ := μ) (R := K) (by omega)).surjective v
    have hd (ψ : Π c : {c : ℕ × ℕ // c ∈ μ.corners},
        StandardYoungTableau (μ.erase c.val) → K) :
        diagonal f *ᵥ cornerFunEquiv (R := K) (by omega) ψ =
          cornerFunEquiv (R := K) (by omega) (fun c =>
            f (extend (YoungDiagram.mem_corners.mp c.property)
              (rowSuperstandard (μ.erase c.val))) • ψ c) := by
      funext T
      obtain ⟨⟨c, U⟩, rfl⟩ := (sigmaCornerEquiv (μ := μ) (by omega)).surjective T
      simp only [sigmaCornerEquiv_apply, Matrix.mulVec_diagonal, cornerFunEquiv_apply_extend,
        Pi.smul_apply, smul_eq_mul]
      rw [hf c.val (YoungDiagram.mem_corners.mp c.property) U (rowSuperstandard _)]
    simp only [mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply, hd,
      seminormalRep_cast_strandIncl_cornerFunEquiv h, map_smul]

/-- A diagonal element of the split Hecke algebra belongs to the prefix relative
commutant exactly when its tableau coefficients are constant on each Young edge.
The full shape and the corner containing the largest label specify that edge. -/
theorem seminormalDiagonal_mem_centralizer_range_strandIncl_iff {n : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)
    (f : (Σ ν : (n + 1).Partition,
      StandardYoungTableau (YoungDiagram.ofPartition ν)) → K) :
    seminormalDiagonal hn f ∈ Subalgebra.centralizer K (Set.range (strandIncl K q n)) ↔
      ∀ (ν : (n + 1).Partition) (c : ℕ × ℕ) (hc : (YoungDiagram.ofPartition ν).IsCorner c)
        (U V : StandardYoungTableau ((YoungDiagram.ofPartition ν).erase c)),
        f ⟨ν, extend hc U⟩ = f ⟨ν, extend hc V⟩ := by
  classical
  have hsmall (d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
      additiveContent ((q : K) ^ 2) d ≠ 0 := hn d hd (by omega)
  constructor
  · intro hf ν
    apply (commute_seminormalRep_strandIncl_diagonal_iff
      (YoungDiagram.card_ofPartition ν).symm hsmall (fun U => f ⟨ν, U⟩)).mp
    intro a
    rw [commute_iff_eq]
    have he := congrArg (fun x => Matrix.toLinAlgEquiv' (seminormalPiEquiv hn x ν))
      ((Subalgebra.mem_centralizer_iff K).mp hf _ ⟨a, rfl⟩)
    simp only [map_mul, Pi.mul_apply, seminormalPiEquiv_seminormalDiagonal] at he
    simpa only [seminormalPiEquiv_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] using he
  · intro hf
    apply (Subalgebra.mem_centralizer_iff K).mpr
    rintro _ ⟨a, rfl⟩
    apply (seminormalPiEquiv hn).injective
    funext ν
    apply Matrix.toLinAlgEquiv'.injective
    have he := ((commute_seminormalRep_strandIncl_diagonal_iff
      (YoungDiagram.card_ofPartition ν).symm hsmall (fun U => f ⟨ν, U⟩)).mpr (hf ν) a).eq
    simp only [map_mul, Pi.mul_apply, seminormalPiEquiv_seminormalDiagonal]
    simpa only [seminormalPiEquiv_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] using he

end TauCeti.TypeAHeckeAlgebra
