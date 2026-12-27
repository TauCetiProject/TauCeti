/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.Infinite

/-!
# The one-row seminormal block

The seminormal block of the one-row partition affords the index character.
Consequently, this character selects the central Young idempotent of that partition.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition)

variable {K : Type*} [Field K] {n : ℕ}

/-- The one-row seminormal block affords the index character. -/
theorem seminormalBlockRep_indiscrete_eq_indexCharacter (q : Kˣ)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    seminormalBlockRep hn (Nat.Partition.indiscrete n) =
      (Algebra.ofId K _).comp ((InfiniteTypeAHeckeAlgebra.indexCharacter K q).comp
        (toInfinite K q n)) := by
  classical
  let p := Nat.Partition.indiscrete n
  let t := StandardYoungTableau.rowSuperstandard (ofPartition p)
  let : Subsingleton (StandardYoungTableau (ofPartition p)) :=
    StandardYoungTableau.subsingleton_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)
  apply hom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.indexCharacter_T, Algebra.ofId_apply,
    Module.algebraMap_end_eq_smul_id]
  apply LinearMap.ext
  intro f
  have hf : f = f t • Pi.single t 1 := by
    funext u
    rw [Subsingleton.elim u t]
    simp
  rw [hf, map_smul, map_smul, LinearMap.smul_apply, LinearMap.id_apply]
  congr 1
  rw [seminormalBlockRep_apply_eq_seminormalRep, cast_T]
  apply seminormalRep_T_single_of_mem_levelParabolicSet_rowIndex
  rw [mem_levelParabolicSet]
  have hrow (x : Fin (ofPartition p).card) : YoungTableau.rowIndex t.toTableau x = 0 := by
    have hx : YoungTableau.rowIndex t.toTableau x < 1 :=
      (t.toTableau.rowIndex_lt_colLen_zero x).trans_le
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)
    omega
  rw [hrow, hrow]

open scoped Classical in
/-- The index character is `1` on the central Young idempotent of the one-row partition and
vanishes on the others. -/
@[simp]
theorem indexCharacter_toInfinite_seminormalCentralIdempotent (q : Kˣ)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (Λ : n.Partition) :
    InfiniteTypeAHeckeAlgebra.indexCharacter K q
        (toInfinite K q n (seminormalCentralIdempotent hn Λ)) =
      if Λ = Nat.Partition.indiscrete n then 1 else 0 := by
  have h := DFunLike.congr_fun (seminormalBlockRep_indiscrete_eq_indexCharacter q hn)
    (seminormalCentralIdempotent hn Λ)
  rw [seminormalBlockRep_seminormalCentralIdempotent] at h
  have h' := congrFun (LinearMap.congr_fun h (fun _ => 1))
    (StandardYoungTableau.rowSuperstandard _)
  by_cases hΛ : Λ = Nat.Partition.indiscrete n <;>
    simpa [AlgHom.comp_apply, Module.algebraMap_end_eq_smul_id, hΛ] using h'.symm

end TauCeti.TypeAHeckeAlgebra
