/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Data.ZMod.Two

/-!
# Stabilizer groups and their codes

A **stabilizer group** on qubits indexed by a finite type `ι` is a subgroup `G` of the units of
the operator algebra on `(ι → ZMod 2) → ℂ` whose elements are scalar multiples `c • X(a) Z(b)`
of Pauli operators with `c ^ 4 = 1`, and which does not contain `-1`. Its **code**
`stabilizerCode G` is the subspace of vectors fixed by every element of `G`.

The main result `TauCeti.finrank_stabilizerCode_mul_natCard` is the dimension formula
`dim (stabilizerCode G) * |G| = 2 ^ |ι|`: the averaging operator
`|G|⁻¹ ∑_{g ∈ G} g` is a projection onto `stabilizerCode G`, and its trace is computed from
the trace orthogonality of the Pauli operators.

## Main definitions

* `TauCeti.IsStabilizerGroup G`: `G` is a stabilizer group.
* `TauCeti.stabilizerCode G`: the code fixed by the stabilizer group `G`.

## Main results

* `TauCeti.finrank_stabilizerCode_mul_natCard`: `dim (stabilizerCode G) * |G| = 2 ^ |ι|`.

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

/-- The **stabilizer code** of `G`: the vectors fixed by every element of `G`. -/
noncomputable def stabilizerCode (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Submodule ℂ ((ι → ZMod 2) → ℂ) :=
  ⨅ g ∈ G, LinearMap.ker ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).mulVecLin - LinearMap.id)

private abbrev mat {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (g : G) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)

private theorem exists_coeff_label
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) (g : G) :
    ∃ p : ℂ × ((ι → ZMod 2) × (ι → ZMod 2)),
      p.1 ^ 4 = 1 ∧ mat g = p.1 • pauliOp p.2.1 p.2.2 := by
  obtain ⟨c, hc, a, b, h⟩ := hG.1 (g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) g.property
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

private lemma mem_four_roots {c : ℂ} (hc : c ^ 4 = 1) :
    c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
  have hc2 : c ^ 2 = 1 ∨ c ^ 2 = -1 := by
    have h : (c ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hc]
    exact sq_eq_one_iff.mp h
  rcases hc2 with h2 | h2
  · rcases sq_eq_one_iff.mp h2 with h | h <;> simp [h]
  · have hsq : c ^ 2 = Complex.I ^ 2 := by rw [h2, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]

private lemma coeff_sq_mul_sign_eq_one {c : ℂ} (hc : c ^ 4 = 1) {p : ZMod 2}
    (hne : c * c * (-1 : ℂ) ^ p.val ≠ -1) : c * c * (-1 : ℂ) ^ p.val = 1 := by
  have hc2 : c ^ 2 = 1 ∨ c ^ 2 = -1 := by
    have h : (c ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hc]
    exact sq_eq_one_iff.mp h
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

/-- Every element of a stabilizer group squares to `1`. -/
theorem IsStabilizerGroup.sq_eq_one {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    g * g = 1 := by
  obtain ⟨c, hc4, a, b, hrep⟩ := hG.1 g hg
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
    exact hG.2 hmem
  have hmat : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    rw [hrep, smul_mul_smul_comm, pauliOp_mul_self, smul_smul,
      coeff_sq_mul_sign_eq_one hc4 hne, one_smul]
  exact Units.ext (by simpa [Units.val_mul] using hmat)

/-- The elements of a stabilizer group commute. -/
theorem IsStabilizerGroup.commute {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hG : IsStabilizerGroup G) {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hg : g ∈ G) (hh : h ∈ G) : Commute g h := by
  rw [Commute, SemiconjBy]
  have hg2 := hG.sq_eq_one hg
  have hh2 := hG.sq_eq_one hh
  have hgh2 := hG.sq_eq_one (G.mul_mem hg hh)
  calc g * h = (g * h)⁻¹ := (inv_eq_of_mul_eq_one_right hgh2).symm
    _ = h⁻¹ * g⁻¹ := mul_inv_rev g h
    _ = h * g := by rw [inv_eq_of_mul_eq_one_right hh2, inv_eq_of_mul_eq_one_right hg2]

/-- The only scalar element of a stabilizer group is the identity. -/
theorem IsStabilizerGroup.eq_one_of_eq_smul_one
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) {c : ℂ}
    (h : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      c • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) : g = 1 := by
  have hsq := hG.sq_eq_one hg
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
    exact hG.2 hmem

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
  let p : G → ℂ × ((ι → ZMod 2) × (ι → ZMod 2)) :=
    fun g => Classical.choose (exists_coeff_label hG g)
  have hp : ∀ g : G, (p g).1 ^ 4 = 1 ∧ mat g = (p g).1 • pauliOp (p g).2.1 (p g).2.2 :=
    fun g => Classical.choose_spec (exists_coeff_label hG g)
  let f : G → {c : ℂ // c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ)} ×
      ((ι → ZMod 2) × (ι → ZMod 2)) :=
    fun g => (⟨(p g).1, mem_four_roots (hp g).1⟩, (p g).2)
  refine Finite.of_injective f ?_
  intro g1 g2 h
  have h1 : (p g1).1 = (p g2).1 := congrArg (fun x => x.1.val) h
  have h2 : (p g1).2 = (p g2).2 :=
    congrArg (fun x : {c : ℂ // c ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ)} ×
      ((ι → ZMod 2) × (ι → ZMod 2)) => x.2) h
  have hm : mat g1 = mat g2 := by
    rw [(hp g1).2, (hp g2).2, h1, h2]
  exact Subtype.ext (Units.ext hm)

private theorem mul_sum_subgroup {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] (g : G) :
    mat g * (∑ h : G, mat h) = ∑ h : G, mat h := by
  rw [Finset.mul_sum]
  have hterm : ∀ h : G, mat g * mat h = mat (g * h) := by
    intro h; simp [mat, Units.val_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h : G => mat (g * h)) (fun k : G => mat k)
    (fun h => by simp [mat, Equiv.coe_mulLeft])

private theorem sum_mul_sum_eq {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] :
    (∑ g : G, mat g) * (∑ h : G, mat h) = (Fintype.card G : ℂ) • (∑ h : G, mat h) := by
  rw [Finset.sum_mul]
  simp_rw [mul_sum_subgroup]
  rw [Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) (∑ h : G, mat h)).symm

private noncomputable def projector (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
    [Fintype G] : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, mat g

/-- A vector lies in the stabilizer code if and only if it is fixed by every element of the
stabilizer group. -/
theorem mem_stabilizerCode_iff
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {v : (ι → ZMod 2) → ℂ} :
    v ∈ stabilizerCode G ↔
      ∀ g ∈ G, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ v = v := by
  simp only [stabilizerCode, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

private theorem mul_projector_eq {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] (g : G) : mat g * projector G = projector G := by
  simp only [projector, mul_smul_comm, mul_sum_subgroup]

private theorem projector_mulVec_mem {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] (x : (ι → ZMod 2) → ℂ) :
    projector G *ᵥ x ∈ stabilizerCode G := by
  rw [mem_stabilizerCode_iff]
  intro g hg
  rw [mulVec_mulVec, mul_projector_eq ⟨g, hg⟩]

private theorem projector_mulVec_eq_of_mem
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} [Fintype G]
    {v : (ι → ZMod 2) → ℂ} (hv : v ∈ stabilizerCode G) :
    projector G *ᵥ v = v := by
  have hgv : ∀ g : G, mat g *ᵥ v = v := fun g => mem_stabilizerCode_iff.mp hv g g.property
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  simp only [projector, smul_mulVec, sum_mulVec]
  simp_rw [hgv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hcard_ne, one_smul]

private theorem isProj_projector {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] :
    LinearMap.IsProj (stabilizerCode G) (projector G).mulVecLin :=
  ⟨fun x => by simpa [Matrix.mulVecLin_apply] using projector_mulVec_mem x,
    fun _ hx => by simpa [Matrix.mulVecLin_apply] using projector_mulVec_eq_of_mem hx⟩

private theorem range_projector_eq_stabilizerCode
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} [Fintype G] :
    LinearMap.range (projector G).mulVecLin = stabilizerCode G := by
  apply le_antisymm
  · rintro v ⟨x, hx⟩
    rw [← hx]
    simpa [Matrix.mulVecLin_apply] using projector_mulVec_mem x
  · intro v hv
    exact ⟨v, by simpa [Matrix.mulVecLin_apply] using projector_mulVec_eq_of_mem hv⟩

private theorem projector_mul_self {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] : projector G * projector G = projector G := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  simp only [projector]
  rw [smul_mul_smul_comm, sum_mul_sum_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hcard_ne,
    mul_one]

private theorem trace_projector {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    [Fintype G] (hG : IsStabilizerGroup G) :
    (projector G).trace = (Fintype.card G : ℂ)⁻¹ * ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
  have hsum_trace : (∑ g : G, (mat g).trace) = ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single (1 : G)]
    · have h1 : mat (1 : G) = 1 := by simp [mat]
      rw [h1]
      simp
    · intro g _ hne
      apply trace_eq_zero_of_label_ne hG g
      intro hzero
      exact hne (eq_one_of_label_zero hG g hzero)
    · intro h
      exact absurd (Finset.mem_univ (1 : G)) h
  rw [projector, trace_smul, trace_sum, hsum_trace, smul_eq_mul]

/-- **Dimension of a stabilizer code**: for a stabilizer group `G` on qubits indexed by a finite
type `ι`, the code `stabilizerCode G` has dimension `2 ^ |ι| / |G|`, that is,
`dim (stabilizerCode G) * |G| = 2 ^ |ι|`. -/
theorem finrank_stabilizerCode_mul_natCard
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hG : IsStabilizerGroup G) :
    finrank ℂ (stabilizerCode G) * Nat.card G = 2 ^ Fintype.card ι := by
  classical
  let := @Fintype.ofFinite G hG.finite
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have htr := trace_projector hG
  have hproj : LinearMap.IsProj (stabilizerCode G) (projector G).mulVecLin := isProj_projector
  have htrace_lin : LinearMap.trace ℂ ((ι → ZMod 2) → ℂ) (projector G).mulVecLin =
      (finrank ℂ (stabilizerCode G) : ℂ) := hproj.trace
  have htrace_mat : (projector G).trace =
      LinearMap.trace ℂ ((ι → ZMod 2) → ℂ) (projector G).mulVecLin :=
    (Matrix.trace_mulVecLin_eq (projector G)).symm
  have hfinrank : (finrank ℂ (stabilizerCode G) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [← htrace_lin, ← htrace_mat]
    exact htr
  have hmul : (finrank ℂ (stabilizerCode G) : ℂ) * (Fintype.card G : ℂ) =
      ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [hfinrank, mul_comm ((Fintype.card G : ℂ)⁻¹ * _) (Fintype.card G : ℂ), ← mul_assoc,
      mul_inv_cancel₀ hcard_ne, one_mul]
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hmul

end TauCeti
