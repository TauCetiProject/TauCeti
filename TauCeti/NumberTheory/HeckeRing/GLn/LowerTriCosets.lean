/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.GroupTheory.DoubleCoset.RightCoset
-- the swap `diag(π, 1) ↦ diag(1, π)` is used only inside the proofs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Right cosets of the `T_v` double coset of `GL₂`

Let `R` be a commutative ring, `K` a commutative `R`-algebra into which `R` injects, and `ϖ ∈ R`
an element whose image `π` in `K` is a unit, and let `U` be the image of `GL₂(R)` in `GL₂(K)`
(`HeckeRing.GLn.integralGL`). This file computes the right cosets `U x` making up the double coset
`U diag(π, 1) U` that indexes the Hecke operator `T_v`, acting on the right on forms of level
`GL₂(R)` by `φ ↦ ∑ φ ∣ x`.

Conjugation by `diag(π, 1)` keeps `w ∈ GL₂(R)` integral exactly when `ϖ` divides its lower left
entry (`TauCeti.diagGL_mul_map_mul_inv_mem_integralGL_iff`). If `ϖ R` is maximal, then
`U diag(π, 1) U` is the union of the cosets `U !![π, 0; α i, 1]` (`TauCeti.lowerTriRep`) and
`U diag(1, π)`
(`TauCeti.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset`), which are
pairwise disjoint when the residues of `α` are distinct and `ϖ` is not a unit
(`TauCeti.pairwise_disjoint_rightCoset_lowerTriRep`,
`TauCeti.disjoint_rightCoset_lowerTriRep_rightCoset_diagGL`): `q + 1` cosets over a local field
with residue field of `q` elements. The analogous decomposition of the `U_v` double coset at the
levels `K₀(ϖᵗ)` and `K₁(ϖᵗ)`, `t ≥ 1`, has `q` cosets and is in
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Congruence/Level/DoubleCoset.lean`.

Inverting these right cosets and translating by the central `π` gives the decomposition of the same
double coset into left cosets `x U`, the ones over which `T_v` sums on `U`-invariant vectors: the
cosets `!![1, 0; α i, π] U` and `diag(π, 1) U` are distinct and fill `U diag(π, 1) U` when the
residues of the `α i` enumerate `R ⧸ ϖ` without repetition (`TauCeti.isCosetSystem_diagGL`).
Conjugating by the swap gives the upper triangular representatives `!![π, α i; 0, 1]` and
`diag(1, π)` of the same left cosets (`TauCeti.isCosetSystem_diagGL_upperTriangular`). In
`TauCeti.isCosetSystem_diagGL_upperTriangular_out` they are indexed by the residue ring `R ⧸ ϖ`
together with one extra point `none`, which stands for the coset of `diag(1, π)`. So there are
`q + 1` left cosets if `R ⧸ ϖ` has `q` elements (`TauCeti.relIndex_diagGL_two`).

For the powers of `t = diag(π, 1)`, two elements `!![1, b; 0, 1] t ^ m` and `!![1, c; 0, 1] t ^ n`
with `b, c ∈ R` lie in the same left coset of `Z U`, where `Z` is the centre of `GL₂(K)`, if and
only if `m = n` and `b ≡ c` modulo `ϖ ^ m`, when `ϖ` is not a unit
(`TauCeti.transvectionUnit_mul_diagGL_pow_inv_mul_mem_center_sup_integralGL_iff`).

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §5.2, for the
  decomposition of `Γ diag(1, p) Γ` into right cosets.
-/

public section

open Function Matrix MulOpposite DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] {ϖ : R}
  {π : Kˣ} {ι : Type*} {α : ι → R}

/-- **Conjugation into `GL₂(R)`.** For `w ∈ GL₂(R)`, the conjugate `diag(π, 1) w diag(π, 1)⁻¹`
lies in the image of `GL₂(R)` exactly when `ϖ` divides the lower left entry of `w`. -/
theorem diagGL_mul_map_mul_inv_mem_integralGL_iff (hπ : algebraMap R K ϖ = π)
    (w : GL (Fin 2) R) :
    GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
        (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈
        HeckeRing.GLn.integralGL R K (Fin 2) ↔
      ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [HeckeRing.GLn.integralGL, MonoidHom.range_eq_map, ← GL2K0_top,
    diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ, Ideal.mul_top, Ideal.mem_span_singleton]

omit [FaithfulSMul R K] in
/-- `diag(1, π)` is the conjugate of `diag(π, 1)` by the permutation matrix of the swap. -/
private theorem diagGL_one_pi_eq (π : Kˣ) :
    GeneralLinearGroup.diagonal ![1, π] = GeneralLinearGroup.map (algebraMap R K)
        (permutationGL (Equiv.swap (0 : Fin 2) 1)) * GeneralLinearGroup.diagonal ![π, 1] *
      (GeneralLinearGroup.map (algebraMap R K) (permutationGL (Equiv.swap (0 : Fin 2) 1)))⁻¹ := by
  rw [map_permutationGL, permutationGL_swap_inv,
    permutationGL_swap_mul_diagGL_mul_permutationGL_swap]

/-- **The right cosets of the `T_v` double coset.** If `ϖ R` is a maximal ideal and every residue
modulo `ϖ` is the residue of some `α i`, then for `U` the image of `GL₂(R)` in `GL₂(K)`, the
double coset `U diag(π, 1) U` is the union of the right cosets `U !![π, 0; α i, 1]` and
`U diag(1, π)`. -/
theorem doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset
    [(Ideal.span {ϖ}).IsMaximal] (hπ : algebraMap R K ϖ = π)
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (GeneralLinearGroup.diagonal ![π, 1])
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))
        (HeckeRing.GLn.integralGL R K (Fin 2)) =
      (⋃ i, op (lowerTriRep π (α i)) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) ∪
        op (GeneralLinearGroup.diagonal ![1, π]) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  rw [Set.union_comm]
  -- index the cosets by `Option`, with `none` for `diag(1, π)`
  refine (doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _ ?_ fun o ↦ ?_).trans
    (Set.iUnion_option fun o ↦ op (o.elim (GeneralLinearGroup.diagonal ![1, π])
      fun i ↦ lowerTriRep π (α i)) • (ι.range : Set (GL (Fin 2) K)))
  · rintro _ ⟨w, rfl⟩
    by_cases h : ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 1
    · -- the bottom row of `w` is `(*, 0)` modulo `ϖ`: the coset of `diag(1, π)`
      refine ⟨none, _, ?_, (inv_mul_cancel_right _ _).symm⟩
      have hw : ϖ ∣ ((w * s : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
        simpa [s, coe_mul_permutationGL_apply] using h
      have := ι.range.mul_mem ((diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hw)
        (ι.range.inv_mem ⟨s, rfl⟩)
      rw [Option.elim_none, diagGL_one_pi_eq (R := R) π]
      convert this using 1
      simp only [ι, s, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
    · -- the bottom row of `w` is `(*, unit)` modulo `ϖ`: the coset of some `lowerTriRep`
      let := Ideal.Quotient.field (Ideal.span {ϖ})
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 1)) :=
        isUnit_iff_ne_zero.mpr (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).mp h)
      obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit (ρ := 1) hα
        (mul_one _) hu
      refine ⟨some i, _, ?_, (inv_mul_cancel_right _ _).symm⟩
      rw [Ideal.span_singleton_one, Ideal.mul_top, one_mul, Ideal.mem_span_singleton] at hi
      rw [Option.elim_some, diagGL_mul_map_mul_inv_lowerTriRep]
      exact (diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hi
  · cases o with
    | none => exact mem_doubleCoset.mpr ⟨ι s, ⟨s, rfl⟩, (ι s)⁻¹, ι.range.inv_mem ⟨s, rfl⟩,
        diagGL_one_pi_eq (R := R) π⟩
    | some i => exact mem_doubleCoset.mpr ⟨1, ι.range.one_mem, _,
        ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i), rfl⟩,
        by rw [Option.elim_some, one_mul, lowerTriRep_def]⟩

/-- **The cosets `GL₂(R) !![π, 0; α i, 1]` are distinct.** If the `α i` have distinct residues
modulo `ϖ`, the right cosets `U !![π, 0; α i, 1]` of the image `U` of `GL₂(R)` in `GL₂(K)` are
pairwise disjoint. -/
theorem pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (α i)) •
      (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  simpa [Ideal.span_singleton_one, GL2K0_top, ← MonoidHom.range_eq_map] using
    GL2K0.pairwise_disjoint_rightCoset_lowerTriRep hπ (one_mem _) hα

/-- **The coset `GL₂(R) diag(1, π)` is distinct from the others.** If `ϖ` is not a unit, then for
`U` the image of `GL₂(R)` in `GL₂(K)` the right cosets `U !![π, 0; c, 1]` and `U diag(1, π)` are
disjoint. -/
theorem disjoint_rightCoset_lowerTriRep_rightCoset_diagGL (hπ : algebraMap R K ϖ = π)
    (hϖ : ¬IsUnit ϖ) (c : R) :
    Disjoint (op (lowerTriRep π c) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)))
      (op (GeneralLinearGroup.diagonal ![1, π]) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  refine Set.disjoint_left.mpr fun y hy hy' ↦ hϖ ?_
  rw [mem_rightCoset_iff] at hy hy'
  have h := ι.range.mul_mem (ι.range.mul_mem (ι.range.inv_mem hy) hy') ⟨s, rfl⟩
  rw [diagGL_one_pi_eq (R := R) π] at h
  have h' : GeneralLinearGroup.diagonal ![π, 1] * ι (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠
      0) c * s) *
      (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈ ι.range := by
    convert h using 1
    simp only [ι, s, lowerTriRep_def, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [diagGL_mul_map_mul_inv_mem_integralGL_iff hπ, coe_mul_permutationGL_apply,
    Equiv.swap_apply_left, ← one_mul (transvectionUnit _ _), coe_mul_transvectionUnit_apply] at h'
  exact isUnit_iff_dvd_one.mpr (by simpa using h')

/-- **A coset system of the `T_v` double coset.** If `ϖ R` is a maximal ideal and the residues
modulo `ϖ` of the `α i` enumerate `R ⧸ ϖ` without repetition, then for `U` the image of `GL₂(R)`
in `GL₂(K)` the left cosets `!![1, 0; α i, π] U` and `diag(π, 1) U` are distinct and their union
is `U diag(π, 1) U`. These are the cosets `x U` over which the operator `T_v` sums on
`U`-invariant vectors, `w ↦ ∑ ρ(x) w`. They are the inverses of the right cosets
`U !![π, 0; -α i, 1]` and `U diag(1, π)`, translated by the central `π`. -/
theorem isCosetSystem_diagGL [(Ideal.span {ϖ}).IsMaximal] (hπ : algebraMap R K ϖ = π)
    (hα : Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    (HeckeRing.GLn.integralGL R K (Fin 2)).IsCosetSystem (HeckeRing.GLn.integralGL R K (Fin 2))
      (GeneralLinearGroup.diagonal ![π, 1]) fun o : Option ι ↦
        o.elim (GeneralLinearGroup.diagonal ![π, 1]) fun i ↦
          GeneralLinearGroup.map (algebraMap R K)
              (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i)) *
            GeneralLinearGroup.diagonal ![1, π] := by
  set U := HeckeRing.GLn.integralGL R K (Fin 2)
  have hϖ : ¬IsUnit ϖ := fun h ↦
    ‹(Ideal.span {ϖ}).IsMaximal›.ne_top (Ideal.span_singleton_eq_top.2 h)
  -- the right cosets `U !![π, 0; -α i, 1]` and `U diag(1, π)`, indexed by `Option ι`
  set y : Option ι → GL (Fin 2) K := fun o ↦
    o.elim (GeneralLinearGroup.diagonal ![1, π]) fun i ↦ lowerTriRep π (-α i)
  have hneg : Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (-α i) := by
    simpa only [map_neg, comp_def, Equiv.neg_apply] using
      (Equiv.neg (R ⧸ Ideal.span {ϖ})).bijective.comp hα
  have hcover : doubleCoset (GeneralLinearGroup.diagonal ![π, 1]) (U : Set (GL (Fin 2) K)) U =
      ⋃ o, op (y o) • (U : Set (GL (Fin 2) K)) := by
    rw [doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset hπ hneg.2,
      Set.iUnion_option, Set.union_comm]
    simp only [y, U, Option.elim_none, Option.elim_some]
  have hdisj : Pairwise (Disjoint on fun o ↦ op (y o) • (U : Set (GL (Fin 2) K))) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact (disjoint_rightCoset_lowerTriRep_rightCoset_diagGL hπ hϖ _).symm
    · exact disjoint_rightCoset_lowerTriRep_rightCoset_diagGL hπ hϖ _
    · exact pairwise_disjoint_rightCoset_lowerTriRep hπ hneg.1 fun h ↦ hij (congrArg some h)
  have hinj : Injective fun o ↦ op (y o) • (U : Set (GL (Fin 2) K)) := fun o o' h ↦ by
    by_contra hne
    have hmem : y o ∈ op (y o) • (U : Set (GL (Fin 2) K)) := mem_own_rightCoset U.toSubmonoid _
    exact Set.disjoint_left.mp (hdisj hne) hmem (h ▸ hmem)
  have hscalar : GeneralLinearGroup.scalar (Fin 2) π * (GeneralLinearGroup.diagonal ![π, 1])⁻¹ =
      GeneralLinearGroup.diagonal ![1, π] := (scalar_mul_inv_diagGL _ _).trans <|
    congrArg _ <| funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  -- inverted, these are left cosets of `U diag(π, 1)⁻¹ U`; translate them by the central `π`
  have h := (Subgroup.isCosetSystem_inv_of_rightCosets hcover hinj).mul_left_of_mem_normalizer
    (c := GeneralLinearGroup.scalar (Fin 2) π) (Subgroup.mem_normalizer_iff.mpr fun κ ↦ by
      rw [GeneralLinearGroup.scalar_commute, mul_inv_cancel_right])
  -- `diag(1, π)` is conjugate to `diag(π, 1)` by the permutation matrix `s ∈ U` of the swap
  have hs : GeneralLinearGroup.map (algebraMap R K)
      (permutationGL (Equiv.swap (0 : Fin 2) 1)) ∈ U := MonoidHom.mem_range.mpr ⟨_, rfl⟩
  rw [hscalar, Subgroup.isCosetSystem_congr_of_mem
    (mem_doubleCoset.mpr ⟨_, hs, _, U.inv_mem hs, diagGL_one_pi_eq (R := R) π⟩)] at h
  convert h using 2 with o
  cases o with
  | none =>
    simp only [y, Option.elim_none]
    rw [← hscalar, _root_.mul_inv_rev, inv_inv, GeneralLinearGroup.scalar_commute,
      inv_mul_cancel_right]
  | some i =>
    simp only [y, Option.elim_some]
    rw [lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv,
      neg_neg, ← mul_assoc, GeneralLinearGroup.scalar_commute, mul_assoc, hscalar]

/-- **An upper triangular coset system of `U diag(π, 1) U`.** If `ϖ R` is a maximal ideal, `π` is
the image of `ϖ` in `K`, and the residues modulo `ϖ` of the `α i` enumerate `R ⧸ ϖ` without
repetition, then for `U` the image of `GL₂(R)` in `GL₂(K)` the left cosets `!![π, α i; 0, 1] U` and
`diag(1, π) U` are distinct and their union is `U diag(π, 1) U`. This is the conjugate of
`isCosetSystem_diagGL` by the swap. -/
theorem isCosetSystem_diagGL_upperTriangular [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    (hα : Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    (HeckeRing.GLn.integralGL R K (Fin 2)).IsCosetSystem (HeckeRing.GLn.integralGL R K (Fin 2))
      (GeneralLinearGroup.diagonal ![π, 1]) fun o : Option ι ↦
        o.elim (GeneralLinearGroup.diagonal ![1, π]) fun i ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K (α i)) *
            GeneralLinearGroup.diagonal ![π, 1] := by
  have hwU : permutationGL (k := K) (Equiv.swap (0 : Fin 2) 1) ∈
      HeckeRing.GLn.integralGL R K (Fin 2) := MonoidHom.mem_range.mpr ⟨_, map_permutationGL _ _⟩
  -- conjugate the lower triangular coset system by the swap
  have h := ((isCosetSystem_diagGL (α := α) hπ hα).mul_left_of_mem hwU).mul_right
    (k := fun _ ↦ permutationGL (Equiv.swap (0 : Fin 2) 1)) fun _ ↦ hwU
  convert h using 2 with o
  cases o with
  | none =>
    rw [Option.elim_none, Option.elim_none, permutationGL_swap_mul_diagGL_mul_permutationGL_swap]
  | some i =>
    rw [Option.elim_some, Option.elim_some, map_transvectionUnit,
      ← permutationGL_swap_mul_diagGL_mul_permutationGL_swap 1 π,
      ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap one_ne_zero,
      Equiv.swap_comm (1 : Fin 2) 0]
    simp only [mul_assoc]
    rw [← mul_assoc (permutationGL _) (permutationGL _), permutationGL_swap_mul_self, one_mul]

/-- **The upper triangular coset system indexed by the residue ring and one extra point.** The
special case of `isCosetSystem_diagGL_upperTriangular` in which `α` is the chosen representative of
a residue class modulo `ϖ`. The extra point `none` stands for the coset of `diag(1, π)`. -/
theorem isCosetSystem_diagGL_upperTriangular_out [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π) :
    (HeckeRing.GLn.integralGL R K (Fin 2)).IsCosetSystem (HeckeRing.GLn.integralGL R K (Fin 2))
      (GeneralLinearGroup.diagonal ![π, 1]) fun o : Option (R ⧸ Ideal.span {ϖ}) ↦
        o.elim (GeneralLinearGroup.diagonal ![1, π]) fun i ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K i.out) *
            GeneralLinearGroup.diagonal ![π, 1] :=
  isCosetSystem_diagGL_upperTriangular hπ <| by
    simpa only [Ideal.Quotient.mk_out, Function.id_def] using bijective_id

/-- The double coset `U diag(π, 1) U` in `GL₂(K)`, for `U` the image of `GL₂(R)`, is the union of
`q + 1` left cosets of `U`, if `ϖ R` is a maximal ideal, `π` is the image of `ϖ` in `K` and `R ⧸ ϖ`
is finite with `q` elements. -/
theorem relIndex_diagGL_two [(Ideal.span {ϖ}).IsMaximal] [Finite (R ⧸ Ideal.span {ϖ})]
    (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      HeckeRing.GLn.integralGL R K (Fin 2)).relIndex (HeckeRing.GLn.integralGL R K (Fin 2)) =
        Nat.card (R ⧸ Ideal.span {ϖ}) + 1 := by
  rw [← (isCosetSystem_diagGL_upperTriangular_out hπ).natCard_eq_relIndex, Finite.card_option]

omit [FaithfulSMul R K] in
/-- For `b ∈ R`, the matrix `t ^ m * !![1, b; 0, 1]` is `!![1, π ^ m * b; 0, 1] * t ^ m`, where
`t = diag(π, 1)` and `π` is the image of `ϖ ∈ R`. -/
theorem diagGL_pow_mul_transvectionUnit_algebraMap (hπ : algebraMap R K ϖ = π) (m : ℕ) (b : R) :
    GeneralLinearGroup.diagonal ![π, 1] ^ m *
        transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K b) =
      transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K (ϖ ^ m * b)) *
        GeneralLinearGroup.diagonal ![π, 1] ^ m := by
  rw [← map_pow, ← mul_inv_eq_iff_eq_mul, diagGL_mul_transvectionUnit_mul_inv]
  simp [hπ]

/-- **Distinct cosets of `Z GL₂(R)`.** Let `ϖ` be a nonunit whose image `π` in `K` is a unit, and
let `t = diag(π, 1)`. For `b, c ∈ R`, the left cosets of `!![1, b; 0, 1] * t ^ m` and
`!![1, c; 0, 1] * t ^ n` for the product of the centre of `GL₂(K)` and `GL₂(R)` are equal if and
only if `m = n` and `b ≡ c` modulo `ϖ ^ m`. -/
theorem transvectionUnit_mul_diagGL_pow_inv_mul_mem_center_sup_integralGL_iff (hϖ : ¬ IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {m n : ℕ} {b c : R} :
    (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K b) *
          GeneralLinearGroup.diagonal ![π, 1] ^ m)⁻¹ *
        (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K c) *
          GeneralLinearGroup.diagonal ![π, 1] ^ n) ∈
      Subgroup.center (GL (Fin 2) K) ⊔ HeckeRing.GLn.integralGL R K (Fin 2) ↔
    m = n ∧ c - b ∈ Ideal.span {ϖ ^ m} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨rfl, hbc⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hbc
    obtain rfl : c = b + ϖ ^ m * d := by rw [← hd, add_sub_cancel]
    -- `!![1, c; 0, 1] * t ^ m = !![1, b; 0, 1] * t ^ m * !![1, d; 0, 1]`
    rw [map_add, transvectionUnit_add, mul_assoc,
      ← diagGL_pow_mul_transvectionUnit_algebraMap hπ, ← mul_assoc (transvectionUnit _ _),
      inv_mul_cancel_left]
    exact Subgroup.mem_sup_right (HeckeRing.GLn.transvectionUnit_algebraMap_mem_integralGL _ _)
  obtain ⟨z, hz, _, ⟨k, rfl⟩, hzk⟩ := Subgroup.mem_sup_of_normal_left.1 h
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [eq_inv_mul_iff_mul_eq] at hzk
  -- the entries of `!![π ^ m, b; 0, 1] * (u • k) = !![π ^ n, c; 0, 1]`
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ :
      ((π : K) ^ m * (u * algebraMap R K (k 0 0)) +
            algebraMap R K b * (u * algebraMap R K (k 1 0)) = (π : K) ^ n ∧
          (π : K) ^ m * (u * algebraMap R K (k 0 1)) +
            algebraMap R K b * (u * algebraMap R K (k 1 1)) = algebraMap R K c) ∧
        k 1 0 = 0 ∧ u * algebraMap R K (k 1 1) = 1 := by
    have he (i j : Fin 2) := congr($hzk i j)
    simpa [← map_pow, Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single] using he
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hdiag : ϖ ^ m * k 0 0 = ϖ ^ n * k 1 1 := hinj <| by
    simp only [h10, map_mul, map_pow, map_zero, hπ] at h00 ⊢
    linear_combination algebraMap R K (k 1 1) * h00 - (π : K) ^ m * algebraMap R K (k 0 0) * h11
  have hoff : k 1 1 * (c - b) = ϖ ^ m * k 0 1 := hinj <| by
    simp only [map_mul, map_pow, map_sub, hπ]
    linear_combination (π : K) ^ m * algebraMap R K (k 0 1) * h11 +
      algebraMap R K b * algebraMap R K (k 1 1) * h11 - algebraMap R K (k 1 1) * h01
  have hdet : IsUnit (k 0 0 * k 1 1) := by
    simpa [Matrix.det_fin_two, h10] using isUnits_det_units k
  obtain ⟨hk0, hk1⟩ := IsUnit.mul_iff.1 hdet
  -- a power of `ϖ` times a unit is not divisible by a higher power of `ϖ`
  have hle {i j : ℕ} {x y : R} (hx : IsUnit x) (hxy : ϖ ^ i * x = ϖ ^ j * y) : j ≤ i := by
    by_contra! hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine hϖ (isUnit_of_dvd_unit ⟨ϖ ^ d * y, hinj ?_⟩ hx)
    refine (π ^ i).isUnit.mul_left_cancel ?_
    have h := congrArg (algebraMap R K) hxy
    simp only [map_mul, map_pow, hπ, Units.val_pow_eq_pow_val] at h ⊢
    linear_combination h
  exact ⟨(hle hk1 hdiag.symm).antisymm (hle hk0 hdiag),
    Ideal.mem_span_singleton.2 <| hk1.dvd_mul_left.1 ⟨_, hoff⟩⟩

end TauCeti
