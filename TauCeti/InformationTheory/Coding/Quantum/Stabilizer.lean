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
public import TauCeti.Data.Complex.FourthRoots
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
import Mathlib.Algebra.CharP.Invertible
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RepresentationTheory.Character
import TauCeti.Data.ZMod.Two

/-!
# Stabilizer groups and their codes

A **stabilizer group** on qubits indexed by a finite type `ι` is a subgroup `G` of the units of
the operator algebra on `(ι → ZMod 2) → ℂ` whose elements are scalar multiples `c • X(a) Z(b)`
of Pauli operators with `c ^ 4 = 1`, and which does not contain `-1`. Its **code**
`stabilizerCode G` is the subspace of vectors fixed by every element of `G`.

The main result `TauCeti.finrank_stabilizerCode_mul_natCard` is the dimension formula
`dim (stabilizerCode G) * |G| = 2 ^ |ι|`. It identifies `stabilizerCode G` with the invariants
of the representation `stabilizerRepresentation G` of `G` on the state space
(`stabilizerCode_eq_invariants`), whose averaging map `Representation.averageMap` is the
projection onto these invariants (`isProj_averageMap_stabilizerRepresentation`); the trace of
the averaging map is computed from the trace orthogonality of the Pauli operators
(`Representation.card_inv_mul_sum_char_eq_finrank`).

## Main definitions

* `TauCeti.IsStabilizerGroup G`: `G` is a stabilizer group.
* `TauCeti.stabilizerCode G`: the code fixed by the stabilizer group `G`.
* `TauCeti.stabilizerRepresentation G`: the action of `G` on the state space by matrix-vector
  multiplication.

## Main results

* `TauCeti.finrank_stabilizerCode_mul_natCard`: `dim (stabilizerCode G) * |G| = 2 ^ |ι|`.
* `TauCeti.stabilizerCode_eq_invariants`: `stabilizerCode G` is the invariant subspace of
  `stabilizerRepresentation G`.
* `TauCeti.isProj_averageMap_stabilizerRepresentation`: the averaging map of
  `stabilizerRepresentation G` is a projection onto `stabilizerCode G`.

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

private abbrev mat {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (g : G) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)

private theorem exists_coeff_label
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) (g : G) :
    ∃ p : ℂ × ((ι → ZMod 2) × (ι → ZMod 2)),
      p.1 ^ 4 = 1 ∧ mat g = p.1 • pauliOp p.2.1 p.2.2 := by
  obtain ⟨c, hc, a, b, h⟩ := hG.exists_eq_smul_pauliOp g.property
  exact ⟨(c, (a, b)), hc, h⟩

private noncomputable def coeff {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G) : ℂ :=
  (Classical.choose (exists_coeff_label hG g)).1

private noncomputable def label {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (Classical.choose (exists_coeff_label hG g)).2

private theorem coeff_pow_four {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G) : coeff hG g ^ 4 = 1 :=
  (Classical.choose_spec (exists_coeff_label hG g)).1

private theorem eq_coeff_smul_pauli {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G) :
    mat g = coeff hG g • pauliOp (label hG g).1 (label hG g).2 :=
  (Classical.choose_spec (exists_coeff_label hG g)).2

private lemma coeff_sq_mul_sign_eq_one {c : ℂ} (hc : c ^ 4 = 1) {p : ZMod 2}
    (hne : c * c * (-1 : ℂ) ^ p.val ≠ -1) : c * c * (-1 : ℂ) ^ p.val = 1 := by
  have hc2 : c ^ 2 = 1 ∨ c ^ 2 = -1 := by
    have hmem := Complex.pow_four_eq_one_iff.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> simp [h, Complex.I_sq]
  have hcc : c * c = 1 ∨ c * c = -1 := by
    rcases hc2 with h | h
    · left; simpa [sq] using h
    · right; simpa [sq] using h
  have hs : (-1 : ℂ) ^ p.val = 1 ∨ (-1 : ℂ) ^ p.val = -1 := by
    rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp [ZMod.val_one]
  rcases hcc with h1 | h1 <;> rcases hs with h2 | h2
  · simp [h1, h2]
  · exfalso; exact hne (by simp [h1, h2])
  · exfalso; exact hne (by simp [h1, h2])
  · simp [h1, h2]

/-- Every element of a stabilizer group satisfies `g * g = 1`. -/
theorem IsStabilizerGroup.mul_self_eq_one
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) : g * g = 1 := by
  obtain ⟨c, hc4, a, b, hrep⟩ := hG.exists_eq_smul_pauliOp hg
  have hne : c * c * (-1 : ℂ) ^ (a ⬝ᵥ b).val ≠ -1 := by
    intro hd
    have hmat : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
        (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = -1 := by
      rw [hrep, smul_mul_smul_comm, pauliOp_mul_self, smul_smul, hd]
      simp
    have hu : g * g = -1 := by
      apply Units.ext
      simpa [Units.val_mul] using hmat
    have hmem : (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∈ G := by
      rw [← hu]
      exact G.mul_mem hg hg
    exact hG.neg_one_notMem hmem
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
  · exfalso
    have hneg : g = -1 := by
      apply Units.ext
      rw [h, hc]
      simp
    have hmem : (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∈ G := by
      rw [← hneg]
      exact hg
    exact hG.neg_one_notMem hmem

private theorem eq_one_of_label_zero {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G)
    (hzero : label hG g = ((0 : ι → ZMod 2), (0 : ι → ZMod 2))) : g = 1 := by
  have hmat : mat g = coeff hG g • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
    rw [eq_coeff_smul_pauli hG g, hzero, pauliOp_zero_zero]
  exact Subtype.ext (hG.eq_one_of_eq_smul_one g.property hmat)

private theorem trace_eq_zero_of_label_ne {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) (g : G)
    (h : label hG g ≠ ((0 : ι → ZMod 2), (0 : ι → ZMod 2))) : (mat g).trace = 0 := by
  rw [eq_coeff_smul_pauli hG g, trace_smul, trace_pauliOp]
  have hmem : ¬ ((label hG g).1 = 0 ∧ (label hG g).2 = 0) := by
    intro hc
    exact h (Prod.ext hc.1 hc.2)
  simp [hmem]

/-- A stabilizer group is finite: its elements are determined by a fourth root of unity and a
Pauli label. -/
theorem IsStabilizerGroup.finite
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) :
    Finite G := by
  classical
  let f : G → {c : ℂ // c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ)} ×
      ((ι → ZMod 2) × (ι → ZMod 2)) :=
    fun g =>
      (⟨coeff hG g, Complex.pow_four_eq_one_iff.mp (coeff_pow_four hG g)⟩, label hG g)
  refine Finite.of_injective f ?_
  intro g1 g2 h
  have hc : coeff hG g1 = coeff hG g2 := congrArg (fun x => x.1.val) h
  have hl : label hG g1 = label hG g2 :=
    congrArg (fun x : {c : ℂ // c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ)} ×
      ((ι → ZMod 2) × (ι → ZMod 2)) => x.2) h
  have hm : mat g1 = mat g2 := by
    rw [eq_coeff_smul_pauli hG g1, eq_coeff_smul_pauli hG g2, hc, hl]
  exact Subtype.ext (Units.ext hm)

/-- The action of a stabilizer group `G` on the state space by matrix-vector multiplication. -/
noncomputable def stabilizerRepresentation
    (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Representation ℂ G ((ι → ZMod 2) → ℂ) :=
  (Matrix.mulVecModuleEnd (R := ℂ) (n := ι → ZMod 2)).comp
    ((Units.coeHom (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)).comp G.subtype)

/-- The stabilizer representation acts by matrix-vector multiplication. -/
@[simp]
theorem stabilizerRepresentation_apply
    (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
    (g : G) (v : (ι → ZMod 2) → ℂ) :
    stabilizerRepresentation G g v =
      ((g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
        Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ v := by
  simp [stabilizerRepresentation]

/-- The stabilizer code is the invariant subspace of the stabilizer representation. -/
theorem stabilizerCode_eq_invariants (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    stabilizerCode G = (stabilizerRepresentation G).invariants := by
  ext v
  rw [Representation.mem_invariants, mem_stabilizerCode_iff]
  constructor
  · intro h g
    simpa [stabilizerRepresentation, mat] using h (g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
      g.property
  · intro h g hg
    simpa [stabilizerRepresentation, mat] using h ⟨g, hg⟩

/-- The averaging map of the stabilizer representation is a projection onto the stabilizer
code. -/
theorem isProj_averageMap_stabilizerRepresentation
    (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
    [Fintype G] [Invertible (Fintype.card G : ℂ)] :
    LinearMap.IsProj (stabilizerCode G) (stabilizerRepresentation G).averageMap := by
  rw [stabilizerCode_eq_invariants]
  exact (stabilizerRepresentation G).isProj_averageMap

private theorem sum_trace_eq {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] (hG : IsStabilizerGroup G) :
    (∑ g : G, (mat g).trace) = ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
  rw [Finset.sum_eq_single (1 : G)]
  · have h1 : mat (1 : G) = 1 := by simp [mat]
    rw [h1]
    simp
  · intro g _ hne
    apply trace_eq_zero_of_label_ne hG g
    intro hzero
    exact hne (eq_one_of_label_zero hG g hzero)
  · simp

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
  let ρ := stabilizerRepresentation G
  have hchar (g : G) : ρ.character g = (mat g).trace := by
    simp only [Representation.character]
    change LinearMap.trace ℂ ((ι → ZMod 2) → ℂ) (mat g).mulVecLin = (mat g).trace
    exact Matrix.trace_mulVecLin_eq (mat g)
  have hsum : (∑ g : G, ρ.character g) = ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    simp_rw [hchar]
    exact sum_trace_eq hG
  have htrace : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g =
      (finrank ℂ (stabilizerCode G) : ℂ) := by
    rw [stabilizerCode_eq_invariants]
    exact ρ.card_inv_mul_sum_char_eq_finrank
  rw [hsum] at htrace
  have hmul : (finrank ℂ (stabilizerCode G) : ℂ) * (Nat.card G : ℂ) =
      ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [← htrace, mul_comm ((Nat.card G : ℂ)⁻¹ * _) (Nat.card G : ℂ), ← mul_assoc,
      mul_inv_cancel₀ hcard_ne, one_mul]
  exact_mod_cast hmul

end TauCeti
