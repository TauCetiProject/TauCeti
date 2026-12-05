/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
public import TauCeti.Algebra.TypeAHeckeAlgebra.Tail
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Young-edge idempotents in the split Hecke tower

The central shape idempotents of two consecutive split Hecke algebras give the branching
idempotents `z_μ z_Λ`. Their action on a tableau corner summand is the identity precisely when
removing that corner leaves shape `μ`. Consequently the product is nonzero exactly on the
Young edges, and these products give a complete orthogonal family in the relative commutant.

The statements use the seminormal split decomposition and require nonvanishing quantum
integers. They include the group-algebra fibres `q² = 1`; they assert no continuation of these
idempotents through singular parameters. Identifying their span with the entire relative
commutant is a separate assertion.

## References

* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*,
  Selecta Math. (N.S.) 2 (1996), 581–605, Section 5.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau Matrix

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- The central idempotent projecting onto the seminormal matrix block of shape `μ`. -/
noncomputable def seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (μ : n.Partition) : TypeAHeckeAlgebra K q n :=
  (seminormalPiEquiv hn).symm (Pi.single μ 1)

/-- In split coordinates the central shape idempotent is the unit of its single block. -/
@[simp]
theorem seminormalPiEquiv_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (μ : n.Partition) :
    seminormalPiEquiv hn (seminormalCentralIdempotent hn μ) = Pi.single μ 1 := by
  exact (seminormalPiEquiv hn).apply_symm_apply _

/-- Shape idempotents are central in the full Hecke algebra. -/
theorem seminormalCentralIdempotent_mem_center
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (μ : n.Partition) :
    seminormalCentralIdempotent hn μ ∈ Subalgebra.center K (TypeAHeckeAlgebra K q n) := by
  classical
  apply Subalgebra.mem_center_iff.mpr
  intro x
  apply (seminormalPiEquiv hn).injective
  funext ν
  simp only [map_mul, Pi.mul_apply, seminormalPiEquiv_seminormalCentralIdempotent]
  by_cases h : ν = μ
  · subst ν
    simp
  · simp [h]

/-- Central shape idempotents are complete and orthogonal. -/
theorem completeOrthogonalIdempotents_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    CompleteOrthogonalIdempotents (seminormalCentralIdempotent hn) := by
  classical
  exact (CompleteOrthogonalIdempotents.single (fun μ : n.Partition =>
    Matrix (StandardYoungTableau (YoungDiagram.ofPartition μ))
      (StandardYoungTableau (YoungDiagram.ofPartition μ)) K)).map
        (seminormalPiEquiv hn).symm.toRingHom

open Classical in
/-- Distinct central shape idempotents are orthogonal. -/
@[simp]
theorem seminormalCentralIdempotent_mul
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (μ ν : n.Partition) :
    seminormalCentralIdempotent hn μ * seminormalCentralIdempotent hn ν =
      if μ = ν then seminormalCentralIdempotent hn μ else 0 :=
  (completeOrthogonalIdempotents_seminormalCentralIdempotent hn).toOrthogonalIdempotents.mul_eq μ ν

/-- The central shape idempotents resolve the identity. -/
@[simp]
theorem sum_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    ∑ μ, seminormalCentralIdempotent hn μ = 1 :=
  (completeOrthogonalIdempotents_seminormalCentralIdempotent hn).complete

open Classical in
/-- A central shape idempotent acts as the identity on that shape and as zero on other shapes.
The cast permits a Young diagram whose cardinality is given separately. -/
@[simp↓]
theorem seminormalRep_cast_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (μ : n.Partition) (ν : YoungDiagram) (h : n = ν.card)
    (hν : ∀ d : ℕ, 0 < d → d < ν.card → additiveContent ((q : K) ^ 2) d ≠ 0) :
    seminormalRep q ν hν
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h
          (seminormalCentralIdempotent hn μ)) =
      if ν = YoungDiagram.ofPartition μ then 1 else 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : n.Partition, YoungDiagram.ofPartition p = ν :=
    ⟨ν.toPartition h.symm, YoungDiagram.ofPartition_toPartition h.symm⟩
  subst ν
  apply (LinearMap.toMatrixAlgEquiv' : Module.End K _ ≃ₐ[K] Matrix _ _ K).injective
  rw [← seminormalPiEquiv_apply hn _ p, seminormalPiEquiv_seminormalCentralIdempotent]
  by_cases hp : p = μ
  · subst p
    simp
  · have hd := mt (fun h => YoungDiagram.ofPartition_injective h) hp
    simp [hp, hd]

variable
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  (hn' : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- The Young-edge idempotent `z_μ z_Λ`, with the smaller central idempotent embedded by adding
an uncrossed last strand. It is zero when the pair is not an edge of the Young graph. -/
noncomputable def seminormalBranchingIdempotent (μ : n.Partition) (Λ : (n + 1).Partition) :
    TypeAHeckeAlgebra K q (n + 1) :=
  strandIncl K q n (seminormalCentralIdempotent hn μ) * seminormalCentralIdempotent hn' Λ

/-- The branching idempotent is the product of the embedded smaller shape block and the larger
shape block. -/
theorem seminormalBranchingIdempotent_def (μ : n.Partition) (Λ : (n + 1).Partition) :
    seminormalBranchingIdempotent hn hn' μ Λ =
      strandIncl K q n (seminormalCentralIdempotent hn μ) * seminormalCentralIdempotent hn' Λ :=
  (rfl)

/-- Every Young-edge idempotent commutes with the entire smaller Hecke algebra. -/
theorem seminormalBranchingIdempotent_mem_centralizer (μ : n.Partition)
    (Λ : (n + 1).Partition) :
    seminormalBranchingIdempotent hn hn' μ Λ ∈
      Subalgebra.centralizer K (strandIncl K q n).range := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have hμ := Subalgebra.mem_center_iff.mp (seminormalCentralIdempotent_mem_center hn μ) x
  have hΛ := Subalgebra.mem_center_iff.mp (seminormalCentralIdempotent_mem_center hn' Λ)
    (strandIncl K q n x)
  have hm := congrArg (strandIncl K q n) hμ
  simp only [map_mul] at hm
  exact Commute.mul_right hm hΛ

open Classical in
/-- Young-edge idempotents of distinct shape pairs are orthogonal. -/
@[simp]
theorem seminormalBranchingIdempotent_mul (μ μ' : n.Partition)
    (Λ Λ' : (n + 1).Partition) :
    seminormalBranchingIdempotent hn hn' μ Λ * seminormalBranchingIdempotent hn hn' μ' Λ' =
      if μ = μ' ∧ Λ = Λ' then seminormalBranchingIdempotent hn hn' μ Λ else 0 := by
  have hc := Subalgebra.mem_center_iff.mp (seminormalCentralIdempotent_mem_center hn' Λ)
    (strandIncl K q n (seminormalCentralIdempotent hn μ'))
  simp only [seminormalBranchingIdempotent_def]
  rw [Commute.mul_mul_mul_comm hc.symm,
    ← map_mul, seminormalCentralIdempotent_mul, seminormalCentralIdempotent_mul]
  split_ifs <;> simp_all

/-- Summing over larger shapes recovers the embedded smaller central idempotent. -/
@[simp]
theorem sum_seminormalBranchingIdempotent_right (μ : n.Partition) :
    ∑ Λ, seminormalBranchingIdempotent hn hn' μ Λ =
      strandIncl K q n (seminormalCentralIdempotent hn μ) := by
  simp only [seminormalBranchingIdempotent_def, ← Finset.mul_sum,
    sum_seminormalCentralIdempotent, mul_one]

/-- Summing over smaller shapes recovers the larger central idempotent. -/
@[simp]
theorem sum_seminormalBranchingIdempotent_left (Λ : (n + 1).Partition) :
    ∑ μ, seminormalBranchingIdempotent hn hn' μ Λ = seminormalCentralIdempotent hn' Λ := by
  simp only [seminormalBranchingIdempotent_def, ← Finset.sum_mul, ← map_sum,
    sum_seminormalCentralIdempotent, map_one, one_mul]

/-- All Young-edge idempotents together form a complete orthogonal family. Pairs which are
not edges contribute zero. -/
theorem completeOrthogonalIdempotents_seminormalBranchingIdempotent :
    CompleteOrthogonalIdempotents (fun p : n.Partition × (n + 1).Partition =>
      seminormalBranchingIdempotent hn hn' p.1 p.2) := by
  classical
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro p r h
    have hne : ¬ (p.1 = r.1 ∧ p.2 = r.2) := fun he => h (Prod.ext he.1 he.2)
    simp [hne]
  · rw [Fintype.sum_prod_type]
    simp only [sum_seminormalBranchingIdempotent_right, ← map_sum,
      sum_seminormalCentralIdempotent, map_one]

open Classical in
/-- An embedded smaller central idempotent selects exactly the corner summands of its shape. -/
theorem seminormalRep_strandIncl_centralIdempotent_comp_extendByZero
    (μ : n.Partition) {ν : YoungDiagram} (h : n + 1 = ν.card)
    (hν : ∀ d : ℕ, 0 < d → d < ν.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner ν c) :
    seminormalRep q ν hν
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h
          (strandIncl K q n (seminormalCentralIdempotent hn μ))) ∘ₗ
        Function.ExtendByZero.linearMap K K (StandardYoungTableau.extend hc) =
      if ν.erase c = YoungDiagram.ofPartition μ then
        Function.ExtendByZero.linearMap K K (StandardYoungTableau.extend hc) else 0 := by
  have hcard : n = (ν.erase c).card := by have := hc.card_erase; omega
  have hi := seminormalRep_cast_strandIncl_comp_extendByZero (hμ := hν) hc
    (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) hcard
      (seminormalCentralIdempotent hn μ))
  have he : AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) hc.card_erase
      (strandIncl K q _ (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) hcard
        (seminormalCentralIdempotent hn μ))) =
      AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) h
        (strandIncl K q n (seminormalCentralIdempotent hn μ)) := by
    -- Identifying the smaller strand counts makes the inner cast the identity.
    subst n
    rfl
  rw [he, seminormalRep_cast_seminormalCentralIdempotent] at hi
  split_ifs at hi ⊢ <;> simpa only [Module.End.one_eq_id, LinearMap.comp_id,
    LinearMap.comp_zero] using hi

open Classical in
/-- Only the larger shape block can be nonzero in the split matrix of a Young-edge idempotent. -/
@[simp↓]
theorem seminormalPiEquiv_seminormalBranchingIdempotent (μ : n.Partition)
    (Λ Ω : (n + 1).Partition) :
    seminormalPiEquiv hn' (seminormalBranchingIdempotent hn hn' μ Λ) Ω =
      if Ω = Λ then seminormalPiEquiv hn'
        (strandIncl K q n (seminormalCentralIdempotent hn μ)) Ω else 0 := by
  rw [seminormalBranchingIdempotent_def, map_mul]
  simp only [Pi.mul_apply, seminormalPiEquiv_seminormalCentralIdempotent]
  by_cases h : Ω = Λ
  · subst Ω
    simp
  · simp [h]

open Classical in
/-- On the larger shape, a Young-edge idempotent projects onto exactly the tableaux obtained
by restoring the corner whose deletion gives the smaller shape. -/
theorem seminormalRep_branchingIdempotent_comp_extendByZero
    (μ : n.Partition) (Λ : (n + 1).Partition) {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner (YoungDiagram.ofPartition Λ) c) :
    seminormalRep q (YoungDiagram.ofPartition Λ)
        (fun d hd hdΛ => hn' d hd (hdΛ.le.trans_eq (YoungDiagram.card_ofPartition Λ)))
        (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q)
          (YoungDiagram.card_ofPartition Λ).symm (seminormalBranchingIdempotent hn hn' μ Λ)) ∘ₗ
        Function.ExtendByZero.linearMap K K (StandardYoungTableau.extend hc) =
      if (YoungDiagram.ofPartition Λ).erase c = YoungDiagram.ofPartition μ then
        Function.ExtendByZero.linearMap K K (StandardYoungTableau.extend hc) else 0 := by
  rw [seminormalBranchingIdempotent_def, map_mul, map_mul,
    seminormalRep_cast_seminormalCentralIdempotent]
  simp only [ite_true, mul_one]
  exact seminormalRep_strandIncl_centralIdempotent_comp_extendByZero hn μ _ _ hc

/-- A Young-edge idempotent is nonzero exactly when deleting a corner of the larger diagram
leaves the smaller diagram. Thus nonedges contribute no spurious branching blocks. -/
@[simp]
theorem seminormalBranchingIdempotent_ne_zero_iff (μ : n.Partition)
    (Λ : (n + 1).Partition) :
    seminormalBranchingIdempotent hn hn' μ Λ ≠ 0 ↔
      ∃ c : {c : ℕ × ℕ // c ∈ (YoungDiagram.ofPartition Λ).corners},
        (YoungDiagram.ofPartition Λ).erase c.val = YoungDiagram.ofPartition μ := by
  classical
  constructor
  · contrapose!
    intro hnone
    apply (seminormalPiEquiv hn').injective
    funext Ω
    rw [seminormalPiEquiv_seminormalBranchingIdempotent, map_zero, Pi.zero_apply]
    split_ifs with hΩ
    · subst Ω
      apply (Matrix.toLinAlgEquiv' : Matrix _ _ K ≃ₐ[K] _).injective
      rw [seminormalPiEquiv_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', map_zero]
      apply LinearMap.ext
      intro ψ
      obtain ⟨φ, rfl⟩ := (StandardYoungTableau.cornerFunEquiv (R := K)
        (by rw [YoungDiagram.card_ofPartition]; omega :
          0 < (YoungDiagram.ofPartition Λ).card)).surjective ψ
      rw [StandardYoungTableau.cornerFunEquiv_eq_sum, map_sum, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro c _
      have hi := seminormalRep_strandIncl_centralIdempotent_comp_extendByZero hn μ
        (YoungDiagram.card_ofPartition Λ).symm
        (fun d hd hdΛ => hn' d hd (hdΛ.le.trans_eq (YoungDiagram.card_ofPartition Λ)))
        (YoungDiagram.mem_corners.mp c.property)
      rw [ite_eq_right (hnone c)] at hi
      exact congrArg (fun f => f (φ c)) hi
    · rfl
  · rintro ⟨c, hc⟩ hzero
    have hi := seminormalRep_branchingIdempotent_comp_extendByZero hn hn' μ Λ
      (YoungDiagram.mem_corners.mp c.property)
    rw [ite_eq_left hc, hzero, map_zero, map_zero, LinearMap.zero_comp] at hi
    have he := congrArg (fun f => f (fun _ => (1 : K))
      (StandardYoungTableau.extend (YoungDiagram.mem_corners.mp c.property)
        (StandardYoungTableau.rowSuperstandard _))) hi
    simp only [LinearMap.zero_apply, Function.ExtendByZero.linearMap_apply_of_injective K
      (StandardYoungTableau.extend_injective _), Pi.zero_apply, zero_ne_one] at he

/-- Conjugation by the positive cycle sends a prefix branching idempotent to the product of
central shape idempotents for the actual shifted-tail inclusion, preserving both shape labels. -/
@[simp]
theorem strandCycleConj_seminormalBranchingIdempotent (μ : n.Partition)
    (Λ : (n + 1).Partition) :
    strandCycleConj q n (seminormalBranchingIdempotent hn hn' μ Λ) =
      tailIncl q n (seminormalCentralIdempotent hn μ) * seminormalCentralIdempotent hn' Λ := by
  have hc : strandCycleConj q n (seminormalCentralIdempotent hn' Λ) =
      seminormalCentralIdempotent hn' Λ := by
    rw [strandCycleConj_apply, Subalgebra.mem_center_iff.mp
      (seminormalCentralIdempotent_mem_center hn' Λ) (strandCycle q n), mul_assoc]
    simp
  rw [seminormalBranchingIdempotent_def, map_mul, strandCycleConj_strandIncl, hc]

/-- The products of shifted-tail and full central shape idempotents are also a complete
orthogonal family, with the same Young-edge labels. -/
theorem completeOrthogonalIdempotents_tail_seminormalCentralIdempotent :
    CompleteOrthogonalIdempotents (fun p : n.Partition × (n + 1).Partition =>
      tailIncl q n (seminormalCentralIdempotent hn p.1) * seminormalCentralIdempotent hn' p.2) := by
  have he : (fun p : n.Partition × (n + 1).Partition =>
      tailIncl q n (seminormalCentralIdempotent hn p.1) * seminormalCentralIdempotent hn' p.2) =
      (strandCycleConj q n).toRingHom ∘
        (fun p => seminormalBranchingIdempotent hn hn' p.1 p.2) :=
    funext fun p => (strandCycleConj_seminormalBranchingIdempotent hn hn' p.1 p.2).symm
  rw [he]
  exact (completeOrthogonalIdempotents_seminormalBranchingIdempotent hn hn').map
    (strandCycleConj q n).toRingHom

end TauCeti.TypeAHeckeAlgebra
