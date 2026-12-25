/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RepresentationTheory.Character
import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.Character.OfGL
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfGL.Invariants

/-!
# Stabilizer groups and their codes

A **stabilizer group** on qubits indexed by a finite type `ι` is a subgroup `G` of the units of
the operator algebra on `(ι → ZMod 2) → ℂ` whose elements are scalar multiples `c • X(a) Z(b)`
of Pauli operators with `c ^ 4 = 1`, and which does not contain `-1`. Its **code**
`stabilizerCode G` is the subspace of vectors fixed by every element of `G`.

The main result `TauCeti.finrank_stabilizerCode_mul_natCard` is the dimension formula
`dim (stabilizerCode G) * |G| = 2 ^ |ι|`. It identifies `stabilizerCode G` with the invariants
of the matrix representation `Representation.ofGL G.subtype` of `G` on the state space
(`stabilizerCode_eq_invariants`), whose averaging map `Representation.averageMap` is the
projection onto these invariants (`isProj_averageMap_ofGL_subtype`); the trace of
the averaging map is computed from the trace orthogonality of the Pauli operators
(`Representation.card_inv_mul_sum_char_eq_finrank`).

## Main definitions

* `TauCeti.IsStabilizerGroup G`: `G` is a stabilizer group.
* `TauCeti.stabilizerCode G`: the code fixed by the stabilizer group `G`.

## Main results

* `TauCeti.finrank_stabilizerCode_mul_natCard`: `dim (stabilizerCode G) * |G| = 2 ^ |ι|`.
* `TauCeti.stabilizerCode_eq_invariants`: `stabilizerCode G` is the invariant subspace of
  `Representation.ofGL G.subtype`.
* `TauCeti.isProj_averageMap_ofGL_subtype`: the averaging map of `Representation.ofGL G.subtype`
  is a projection onto `stabilizerCode G`;
  `TauCeti.IsStabilizerGroup.isHermitian_toMatrix'_averageMap` says that its matrix is Hermitian.
* `TauCeti.IsStabilizerGroup.mono`, `TauCeti.isStabilizerGroup_bot`: subgroups of stabilizer groups
  and the trivial group are stabilizer groups.
* `TauCeti.stabilizerCode_antitone`, `TauCeti.stabilizerCode_bot`,
  `TauCeti.stabilizerCode_closure`: the dependence of the code on the group.

## References

* Daniel Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3.1, Theorem 5;
  arXiv:0904.2557.
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2, Theorem 1;
  arXiv:quant-ph/9608006.
-/

public section

open Matrix Module

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **stabilizer group** on qubits indexed by `ι`: a subgroup of the units of the operator
algebra all of whose elements are `c • X(a) Z(b)` with `c ^ 4 = 1`, and which does not contain
`-1`. -/
noncomputable def IsStabilizerGroup (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) : Prop :=
  (∀ g ∈ G, ∃ c : ℂ, c ^ 4 = 1 ∧
      ∃ a b : ι → ZMod 2, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • pauliOp a b) ∧
    (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∉ G

/-- The defining property of `IsStabilizerGroup`: all elements are Pauli multiples with a fourth
root of unity coefficient, and `-1` is not in the group. -/
theorem isStabilizerGroup_iff {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} :
    IsStabilizerGroup G ↔
      (∀ g ∈ G, ∃ c : ℂ, c ^ 4 = 1 ∧
          ∃ a b : ι → ZMod 2, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • pauliOp a b) ∧
        (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∉ G :=
  Iff.rfl

/-- Every element of a stabilizer group is a scalar multiple of a Pauli operator by a fourth root
of unity. -/
theorem IsStabilizerGroup.exists_eq_smul_pauliOp
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    ∃ c : ℂ, c ^ 4 = 1 ∧
      ∃ a b : ι → ZMod 2, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • pauliOp a b :=
  (isStabilizerGroup_iff.mp hG).1 g hg

/-- `-1` does not belong to a stabilizer group. -/
theorem IsStabilizerGroup.neg_one_notMem
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) :
    (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∉ G :=
  (isStabilizerGroup_iff.mp hG).2

/-- A subgroup of a stabilizer group is a stabilizer group. -/
theorem IsStabilizerGroup.mono
    {G H : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    (hHG : H ≤ G) : IsStabilizerGroup H :=
  isStabilizerGroup_iff.mpr
    ⟨fun _ hg => hG.exists_eq_smul_pauliOp (hHG hg), fun h => hG.neg_one_notMem (hHG h)⟩

/-- The trivial group is a stabilizer group. -/
@[simp]
theorem isStabilizerGroup_bot :
    IsStabilizerGroup (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) := by
  refine isStabilizerGroup_iff.mpr ⟨fun g hg => ⟨1, one_pow 4, 0, 0, ?_⟩, fun h => ?_⟩
  · rw [Subgroup.mem_bot.mp hg, Units.val_one, one_smul, pauliOp_zero_zero]
  · -- Compare the first diagonal entries of `-1` and `1`.
    have h1 := congrArg (fun g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ => g.val 0 0)
      (Subgroup.mem_bot.mp h)
    norm_num at h1

/-- The matrix of an element of a stabilizer group is not `-1`. -/
private theorem IsStabilizerGroup.val_ne_neg_one
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) ≠ -1 := fun h =>
  hG.neg_one_notMem ((Units.ext (by simpa using h) : g = -1) ▸ hg)

/-- The **stabilizer code** of `G`: the vectors fixed by every element of `G`. -/
noncomputable def stabilizerCode (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Submodule ℂ ((ι → ZMod 2) → ℂ) :=
  ⨅ g ∈ G, LinearMap.ker ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).mulVecLin - LinearMap.id)

/-- A vector lies in the stabilizer code if and only if it is fixed by every element of the
stabilizer group. -/
@[simp]
theorem mem_stabilizerCode_iff
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {v : (ι → ZMod 2) → ℂ} :
    v ∈ stabilizerCode G ↔
      ∀ g ∈ G, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ v = v := by
  simp only [stabilizerCode, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

/-- A larger group has a smaller stabilizer code. -/
theorem stabilizerCode_antitone : Antitone (stabilizerCode (ι := ι)) := fun _ _ hGH _ hv =>
  mem_stabilizerCode_iff.mpr fun g hg => mem_stabilizerCode_iff.mp hv g (hGH hg)

/-- The stabilizer code of the trivial group is the whole state space. -/
@[simp]
theorem stabilizerCode_bot :
    stabilizerCode (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) = ⊤ := by
  ext v
  simp [Subgroup.mem_bot]

/-- If `c ^ 4 = 1`, then `c ^ 2` times a sign is `1` unless it is `-1`. -/
private lemma coeff_sq_mul_sign_eq_one {c : ℂ} (hc : c ^ 4 = 1) {n : ℕ}
    (hne : c * c * (-1 : ℂ) ^ n ≠ -1) : c * c * (-1 : ℂ) ^ n = 1 := by
  refine (sq_eq_one_iff.mp ?_).resolve_right hne
  rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> linear_combination hc

/-- Every element of a stabilizer group satisfies `g * g = 1`. -/
theorem IsStabilizerGroup.mul_self_eq_one
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) : g * g = 1 := by
  obtain ⟨c, hc4, a, b, hrep⟩ := hG.exists_eq_smul_pauliOp hg
  have hne : c * c * (-1 : ℂ) ^ (a ⬝ᵥ b).val ≠ -1 := by
    intro hd
    refine hG.val_ne_neg_one (G.mul_mem hg hg) ?_
    rw [Units.val_mul, hrep, smul_mul_smul_comm, pauliOp_mul_self, smul_smul, hd]
    simp
  have hmat : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    rw [hrep, smul_mul_smul_comm, pauliOp_mul_self, smul_smul,
      coeff_sq_mul_sign_eq_one hc4 hne, one_smul]
  exact Units.ext (by simpa [Units.val_mul] using hmat)

/-- The elements of a stabilizer group commute. -/
theorem IsStabilizerGroup.commute
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hh : h ∈ G) :
    Commute g h := by
  have h2 : ∀ x : G, orderOf x ∣ 2 := fun x =>
    orderOf_dvd_of_pow_eq_one (by
      apply Subtype.ext
      simpa [sq, Units.val_mul] using hG.mul_self_eq_one x.property)
  exact (Commute.of_orderOf_dvd_two h2 ⟨g, hg⟩ ⟨h, hh⟩).map G.subtype

/-- The only scalar element of a stabilizer group is the identity. -/
theorem IsStabilizerGroup.eq_one_of_eq_smul_one
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) {c : ℂ}
    (h : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      c • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) : g = 1 := by
  have hsq := hG.mul_self_eq_one hg
  have hmat : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hsq
  have hc2smul :
      (c * c) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    calc (c * c) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
        = (c • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) *
            (c • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) := by
            rw [smul_mul_smul_comm, mul_one]
      _ = (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
            (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by rw [h]
      _ = 1 := hmat
  have hc2 : c * c = 1 := by
    have h00 := congrFun (congrFun hc2smul (0 : ι → ZMod 2)) (0 : ι → ZMod 2)
    simpa using h00
  rcases sq_eq_one_iff.mp (by simpa [sq] using hc2) with hc | hc
  · apply Units.ext
    rw [h, hc, one_smul]
    simp
  · exact absurd (by rw [h, hc]; simp) (hG.val_ne_neg_one hg)

/-- A stabilizer group is finite: its elements are determined by a fourth root of unity and a
Pauli label. -/
theorem IsStabilizerGroup.finite
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) :
    Finite G := by
  have hfin : (Set.range fun p : Polynomial.nthRootsFinset 4 (1 : ℂ) ×
      ((ι → ZMod 2) × (ι → ZMod 2)) ↦ (p.1 : ℂ) • pauliOp p.2.1 p.2.2).Finite :=
    Set.finite_range _
  refine Set.Finite.of_injOn (f := Units.val) (s := (G : Set _)) ?_ Units.val_injective.injOn hfin
  intro g hg
  obtain ⟨c, hc, a, b, h⟩ := hG.exists_eq_smul_pauliOp hg
  exact ⟨(⟨c, (Polynomial.mem_nthRootsFinset (by norm_num) 1).mpr hc⟩, (a, b)), h.symm⟩

/-- The stabilizer code is the invariant subspace of the action of `G` on the state space by
matrix-vector multiplication. -/
theorem stabilizerCode_eq_invariants (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    stabilizerCode G = (Representation.ofGL G.subtype).invariants := by
  ext v
  simp only [mem_stabilizerCode_iff, Representation.mem_invariants_ofGL, Subtype.forall,
    Subgroup.coe_subtype]

/-- The stabilizer code of a generated subgroup consists of the vectors fixed by the generators. -/
theorem stabilizerCode_closure (S : Set (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    stabilizerCode (Subgroup.closure S) =
      ⨅ g ∈ S, LinearMap.ker
        ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).mulVecLin - LinearMap.id) := by
  ext v
  rw [stabilizerCode_eq_invariants, Representation.mem_invariants_iff_of_closure_eq_top _
    (Subgroup.closure_closure_coe_preimage (k := S))]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
    LinearMap.id_apply, sub_eq_zero, Set.mem_preimage, Subtype.forall]
  exact ⟨fun h g hg => by simpa using h g (Subgroup.subset_closure hg) hg,
    fun h g _ hg => by simpa using h g hg⟩

/-- The averaging map of the action of `G` on the state space is a projection onto the stabilizer
code. -/
theorem isProj_averageMap_ofGL_subtype
    (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
    [Fintype G] [Invertible (Fintype.card G : ℂ)] :
    LinearMap.IsProj (stabilizerCode G) (Representation.ofGL G.subtype).averageMap := by
  rw [stabilizerCode_eq_invariants]
  exact (Representation.ofGL G.subtype).isProj_averageMap

/-- The elements of a stabilizer group are Hermitian. -/
theorem IsStabilizerGroup.isHermitian
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).IsHermitian := by
  obtain ⟨c, hc, a, b, h⟩ := hG.exists_eq_smul_pauliOp hg
  have hu : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ * g = 1 := by
    rw [h, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_pauliOp_mul_self, Complex.star_def,
      Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hc (by norm_num)]
    simp
  have hsq : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * g = 1 := by
    simpa using congrArg Units.val (hG.mul_self_eq_one hg)
  calc (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ
      = (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ * (g * g) := by rw [hsq, mul_one]
    _ = g := by rw [← mul_assoc, hu, one_mul]

/-- The averaging map of a stabilizer group is self-adjoint, that is, its matrix is Hermitian. With
`TauCeti.isProj_averageMap_ofGL_subtype` it is the orthogonal projection onto the stabilizer
code. -/
theorem IsStabilizerGroup.isHermitian_toMatrix'_averageMap
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    [Fintype G] [Invertible (Fintype.card G : ℂ)] :
    (LinearMap.toMatrix' (Representation.ofGL G.subtype).averageMap).IsHermitian := by
  rw [Representation.toMatrix'_averageMap_ofGL, IsHermitian, conjTranspose_smul,
    conjTranspose_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun g _ => hG.isHermitian g.property

/-- A nonidentity element of a stabilizer group has trace zero. -/
theorem IsStabilizerGroup.trace_eq_zero
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hne : g ≠ 1) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).trace = 0 := by
  obtain ⟨c, -, a, b, h⟩ := hG.exists_eq_smul_pauliOp hg
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hne (hG.eq_one_of_eq_smul_one hg (by rw [h, pauliOp_zero_zero]))
  simp [h, trace_smul, trace_pauliOp, hab]

/-- **Dimension of a stabilizer code**: for a stabilizer group `G` on qubits indexed by a finite
type `ι`, the code `stabilizerCode G` has dimension `2 ^ |ι| / |G|`, that is,
`dim (stabilizerCode G) * |G| = 2 ^ |ι|`. -/
theorem finrank_stabilizerCode_mul_natCard
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) :
    finrank ℂ (stabilizerCode G) * Nat.card G = 2 ^ Fintype.card ι := by
  classical
  let := @Fintype.ofFinite G hG.finite
  have hpos : 0 < Nat.card G := Nat.card_pos_iff.mpr ⟨⟨1⟩, hG.finite⟩
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  let := invertibleOfNonzero hcard_ne
  let ρ := Representation.ofGL G.subtype
  have hsum : (∑ g : G, ρ.character g) = ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp [Representation.char_one]
    · intro g _ hne
      rw [Representation.character_ofGL_apply]
      exact hG.trace_eq_zero g.property (by simpa using hne)
    · simp
  have htrace : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g =
      (finrank ℂ (stabilizerCode G) : ℂ) := by
    rw [stabilizerCode_eq_invariants]
    exact ρ.card_inv_mul_sum_char_eq_finrank
  rw [hsum] at htrace
  have hmul := (inv_mul_eq_iff_eq_mul₀ hcard_ne).mp htrace
  rw [mul_comm]
  exact_mod_cast hmul.symm

end TauCeti
