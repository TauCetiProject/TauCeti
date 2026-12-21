/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Specht
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# Traces of central Young idempotents and seminormal characters

At a group-algebra parameter `q = q⁻¹` a module over the type-A Hecke algebra is a representation
of the symmetric group, and the trace of a Hecke element on it is a linear function of the
character of that representation
(`TauCeti.TypeAHeckeAlgebra.trace_eq_sum_trace_of_character_eq_sum`). The central shape
idempotent `z_Λ` acts on the seminormal block of a shape `μ` as the identity if `μ = Λ` and as
zero otherwise, so its trace there is `f^Λ` or `0`. In characteristic zero the rank of an
idempotent is its trace. Hence, on a module whose character is the sum of the seminormal block
characters over a finite set of shapes, the image of `z_Λ` has dimension `f^Λ` if `Λ` lies in the
set and `0` otherwise
(`TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`).

To apply this to modules described by symmetric-group characters, the file identifies the
character of the seminormal block of a partition `ν` at parameter one with the integer Specht
character `χ^ν`, over every field of characteristic zero. The seminormal matrices are rational,
so the character is computed over `ℚ`, where the seminormal block is the Specht module
(`TauCeti.TypeAHeckeAlgebra.spechtEquivSeminormalBlock`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.seminormalBlockRep_seminormalCentralIdempotent`: `z_Λ` acts on the
  seminormal block of `μ` as `1` if `μ = Λ` and as `0` otherwise.
* `TauCeti.TypeAHeckeAlgebra.trace_eq_sum_trace_of_character_eq_sum`: traces of Hecke elements
  are additive in the group characters at a group-algebra parameter.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`: the
  dimension of the image of `z_Λ` on a module with a sum of seminormal characters.
* `TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_seminormalBlockRep_one`: at
  parameter one, the seminormal block of `ν` has the character `χ^ν`.

## References

* A. Young, *On quantitative substitutional analysis* (sixth paper), Proc. London Math. Soc. (2)
  34 (1932), 196–230, for the seminormal form.
* A. Ram, *Seminormal representations of Weyl groups and Iwahori-Hecke algebras*, Proc. London
  Math. Soc. 75 (1997), 99–133.
-/

public section

open _root_.Representation YoungDiagram Module

namespace TauCeti.TypeAHeckeAlgebra

section Field

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- The trace of a Hecke element on the seminormal block of a shape is the trace of its matrix
in that block. -/
theorem trace_seminormalBlockRep (μ : n.Partition) (a : TypeAHeckeAlgebra K q n) :
    LinearMap.trace K _ (seminormalBlockRep hn μ a) = (seminormalPiEquiv hn a μ).trace := by
  rw [← Matrix.trace_mulVecLin_eq]
  exact congrArg _ (LinearMap.ext fun v => seminormalBlockRep_apply hn μ a v)

/-- A central shape idempotent acts on the seminormal block of a shape as the identity when the
shapes agree and as zero otherwise. -/
@[simp]
theorem seminormalBlockRep_seminormalCentralIdempotent (μ Λ : n.Partition) :
    seminormalBlockRep hn μ (seminormalCentralIdempotent hn Λ) = if μ = Λ then 1 else 0 := by
  apply LinearMap.ext fun v => ?_
  rw [seminormalBlockRep_apply, seminormalPiEquiv_seminormalCentralIdempotent]
  split_ifs with h
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The trace of a central shape idempotent on the seminormal block of a shape is the number of
standard tableaux of that shape when the shapes agree, and zero otherwise. -/
theorem trace_seminormalBlockRep_seminormalCentralIdempotent (μ Λ : n.Partition) :
    LinearMap.trace K _ (seminormalBlockRep hn μ (seminormalCentralIdempotent hn Λ)) =
      if μ = Λ then (standardCount (ofPartition Λ) : K) else 0 := by
  rw [seminormalBlockRep_seminormalCentralIdempotent]
  split_ifs with h
  · subst h
    rw [LinearMap.trace_one, Module.finrank_fintype_fun_eq_card, standardCount_def]
  · simp

end Field

section GroupAlgebra

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (hq : q = q⁻¹)

/-- At a group-algebra parameter, the trace of every Hecke element on a module is determined by
the character of the corresponding group representation. If that character is a finite sum of
characters of other Hecke modules, then so is the trace of every element. -/
theorem trace_eq_sum_trace_of_character_eq_sum {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} (s : Finset ι) {V' : ι → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module K (V' i)]
    (φ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V)
    (ψ : ∀ i, TypeAHeckeAlgebra K q n →ₐ[K] Module.End K (V' i))
    (h : (groupRepresentationEquiv cs hq φ).character =
      ∑ i ∈ s, (groupRepresentationEquiv cs hq (ψ i)).character)
    (x : TypeAHeckeAlgebra K q n) :
    LinearMap.trace K V (φ x) = ∑ i ∈ s, LinearMap.trace K (V' i) (ψ i x) := by
  have hlin : (LinearMap.trace K V).comp
        (φ.toLinearMap.comp (groupAlgebraEquiv cs hq).symm.toLinearMap) =
      ∑ i ∈ s, (LinearMap.trace K (V' i)).comp
        ((ψ i).toLinearMap.comp (groupAlgebraEquiv cs hq).symm.toLinearMap) := by
    refine MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
    simpa [groupAlgebraEquiv_symm_single, character, Finset.sum_apply] using congrFun h w
  simpa using LinearMap.congr_fun hlin (groupAlgebraEquiv cs hq x)

/-- At a group-algebra parameter in characteristic zero, the image of a central shape idempotent
on a module whose character is a sum of seminormal block characters over a finite set of shapes
has dimension the number of standard tableaux of the shape if it occurs in the set, and zero
otherwise. -/
theorem finrank_range_seminormalCentralIdempotent_of_character_eq_sum [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (φ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V) (s : Finset n.Partition)
    (h : (groupRepresentationEquiv cs hq φ).character =
      ∑ μ ∈ s, (groupRepresentationEquiv cs hq (seminormalBlockRep hn μ)).character)
    (Λ : n.Partition) :
    finrank K (LinearMap.range (φ (seminormalCentralIdempotent hn Λ))) =
      if Λ ∈ s then standardCount (ofPartition Λ) else 0 := by
  have hP : IsIdempotentElem (φ (seminormalCentralIdempotent hn Λ)) :=
    ((completeOrthogonalIdempotents_seminormalCentralIdempotent hn).idem Λ).map φ
  apply Nat.cast_injective (R := K)
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hP).trace,
    trace_eq_sum_trace_of_character_eq_sum cs hq s φ _ h]
  simp_rw [trace_seminormalBlockRep_seminormalCentralIdempotent, Finset.sum_ite_eq']
  split_ifs <;> simp

end GroupAlgebra

section One

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **Young's seminormal form has the Specht character.** Over a field of characteristic zero, the
seminormal block of a partition `ν` at parameter one, as a representation of the symmetric group,
has the integer Specht character `χ^ν`. The seminormal matrices are rational, so the character is
computed over `ℚ`, where the seminormal block is the Specht module. -/
theorem character_groupRepresentationEquiv_seminormalBlockRep_one (ν : n.Partition)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    (groupRepresentationEquiv (permCoxeterSystem n) inv_one.symm
      (seminormalBlockRep hn ν)).character σ = spechtChar ν σ := by
  have hℚ : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : ℚˣ) : ℚ) ^ 2) d ≠ 0 :=
    fun d hd _ => by simpa [additiveContent_one] using hd.ne'
  have h1 : algebraMap ℚ K ((1 : ℚˣ) : ℚ) = ((1 : Kˣ) : K) := by simp
  have hchar := congrFun (char_iso (spechtEquivSeminormalBlock ℚ ν hℚ)) σ
  have hs : (spechtChar ν σ : ℚ) =
      LinearMap.trace ℚ _ ((spechtModule (R := ℚ) ν).ρ σ) := spechtChar_cast ν σ
  simp only [character, groupRepresentationEquiv_apply, trace_seminormalBlockRep] at hchar ⊢
  rw [← map_Tw _ h1, seminormalPiEquiv_map h1 hℚ hn, ← AddMonoidHom.map_trace (algebraMap ℚ K),
    ← hchar, ← hs, map_intCast]

/-- Over `ℂ`, the class function of the seminormal block of a partition at parameter one is the
character of the complex Specht module. -/
theorem ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one {m : ℕ} (μ : m.Partition)
    (hm : ∀ d : ℕ, 0 < d → d ≤ m → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0) :
    ClassFunction.ofCharacter
        (groupRepresentationEquiv (permCoxeterSystem m) inv_one.symm (seminormalBlockRep hm μ)) =
      ClassFunction.ofCharacter (spechtModuleℂ μ).ρ :=
  Subtype.ext <| funext fun σ => by
    rw [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply,
      character_groupRepresentationEquiv_seminormalBlockRep_one]
    exact (character_spechtModuleℂ_intCast μ σ).symm

end One

end TauCeti.TypeAHeckeAlgebra
