/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.ZMod.Two

/-!
# Stabilizer groups and stabilizer codes

A **stabilizer group** on qubits indexed by a finite type `ι` is a subgroup `G` of the invertible
operators on `(ι → ZMod 2) → ℂ` whose elements all belong to the Pauli group — that is, have the
form `c • X(a) Z(b)` with `c ^ 4 = 1` — and which does not contain `-1`. Its **stabilizer code**
`G.stabilizerCode` is the subspace of vectors fixed by every element of `G`.

Excluding `-1` forces strong algebraic rigidity:

* every element of `G` squares to `1` and is therefore both unitary and Hermitian;
* the only scalar multiple of the identity in `G` is `1`;
* `G` is abelian, since two anticommuting Pauli operators have commutator `-1`;
* each Pauli label `(a, b)` arises from at most one element of `G`, so `G` is finite.

The averaging operator `G.stabilizerProj = |G|⁻¹ ∑_{g ∈ G} g` is the orthogonal projection onto
`G.stabilizerCode`. Its trace is therefore `dim (G.stabilizerCode)` on the one hand, and
`2 ^ |ι| / |G|` on the other (since every non-identity element of `G` has a nonzero Pauli label
and hence trace `0`). This yields the dimension formula
`dim (G.stabilizerCode) * |G| = 2 ^ |ι|`.

## Main definitions

* `TauCeti.pauliHermUnit`: the Hermitian Pauli involution `i ^ (a ⬝ᵥ b) X(a) Z(b)` as a unit.
* `Subgroup.IsStabilizerGroup`: the predicate that a subgroup of invertible operators is a
  stabilizer group.
* `Subgroup.stabilizerCode`: the subspace of vectors fixed by every element of `G`.
* `Subgroup.stabilizerProj`: the averaging operator `|G|⁻¹ ∑_{g ∈ G} g`.

## Main results

* `Subgroup.IsStabilizerGroup.mul_self`, `Subgroup.IsStabilizerGroup.inv_eq_self`,
  `Subgroup.IsStabilizerGroup.mem_unitaryGroup`, `Subgroup.IsStabilizerGroup.isHermitian`:
  every element of a stabilizer group is a Hermitian unitary involution.
* `Subgroup.IsStabilizerGroup.commute`: every stabilizer group is commutative.
* `Subgroup.IsStabilizerGroup.eq_of_eq_smul_pauliOp`, `Subgroup.IsStabilizerGroup.finite`:
  elements of a stabilizer group are determined by their Pauli labels, so `G` is finite.
* `Subgroup.IsStabilizerGroup.isStarProjection_stabilizerProj`: `G.stabilizerProj` is the
  orthogonal projection onto `G.stabilizerCode`.
* `Subgroup.IsStabilizerGroup.finrank_stabilizerCode_mul_natCard`:
  `dim (G.stabilizerCode) * Nat.card G = 2 ^ Fintype.card ι`.

## References

* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3, Theorem 5;
  arXiv:0904.2557.
-/

public section

open Matrix Module

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hermitian Pauli involution `i ^ (a ⬝ᵥ b) X(a) Z(b)` as an invertible operator. -/
noncomputable def pauliHermUnit (a b : ι → ZMod 2) :
    (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ :=
  Units.mkOfMulEqOne (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b)
    (Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b) (I_pow_smul_pauliOp_mul_self a b)

/-- The underlying matrix of `TauCeti.pauliHermUnit a b` is `i ^ (a ⬝ᵥ b) X(a) Z(b)`. -/
@[simp]
theorem coe_pauliHermUnit (a b : ι → ZMod 2) :
    (pauliHermUnit a b : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      Complex.I ^ (a ⬝ᵥ b).val • pauliOp a b :=
  (rfl)

/-- Every `TauCeti.pauliHermUnit` squares to `1`. -/
@[simp]
theorem pauliHermUnit_mul_self (a b : ι → ZMod 2) :
    pauliHermUnit a b * pauliHermUnit a b = 1 :=
  Units.ext (I_pow_smul_pauliOp_mul_self a b)

/-- The inverse of `TauCeti.pauliHermUnit` is itself. -/
@[simp]
theorem pauliHermUnit_inv (a b : ι → ZMod 2) :
    (pauliHermUnit a b)⁻¹ = pauliHermUnit a b :=
  inv_eq_of_mul_eq_one_right (pauliHermUnit_mul_self a b)

end TauCeti

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}

/-- A subgroup of the invertible operators on qubits indexed by `ι` is a **stabilizer group**
when every element is a Pauli operator `c • X(a) Z(b)` with `c ^ 4 = 1` and `-1` does not lie
in the subgroup. -/
def IsStabilizerGroup (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) : Prop :=
  (∀ g ∈ G, ∃ c : ℂ, c ^ 4 = 1 ∧ ∃ a b : ι → ZMod 2,
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b) ∧
    (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∉ G

/-- The defining characterization of `Subgroup.IsStabilizerGroup`. -/
theorem isStabilizerGroup_iff :
    G.IsStabilizerGroup ↔
      (∀ g ∈ G, ∃ c : ℂ, c ^ 4 = 1 ∧ ∃ a b : ι → ZMod 2,
          (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b) ∧
        (-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) ∉ G :=
  Iff.rfl

/-- The trivial subgroup is a stabilizer group. -/
theorem isStabilizerGroup_bot :
    (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ).IsStabilizerGroup := by
  refine ⟨fun g hg ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_bot.mp hg]
    exact ⟨1, by norm_num, 0, 0, by simp⟩
  · have h' : ((-1 : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
        Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) 0 0 = 1 := by
      have hm := congrArg Units.val (mem_bot.mp h)
      simpa using congrFun (congrFun hm 0) 0
    norm_num at h'

/-- Every subgroup of a stabilizer group is a stabilizer group. -/
theorem IsStabilizerGroup.mono (hG : G.IsStabilizerGroup) (hHG : H ≤ G) : H.IsStabilizerGroup :=
  ⟨fun g hg ↦ hG.1 g (hHG hg), fun h ↦ hG.2 (hHG h)⟩

/-- Every element of a stabilizer group squares to `1`. -/
theorem IsStabilizerGroup.mul_self (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) : g * g = 1 := by
  obtain ⟨c, hc, a, b, hgc⟩ := hG.1 g hg
  have hsq : ((g * g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
      Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = (c ^ 2 * (-1 : ℂ) ^ (a ⬝ᵥ b).val) • 1 := by
    rw [Units.val_mul, hgc, smul_mul_smul_comm, TauCeti.pauliOp_mul_self, smul_smul, ← sq]
  have hsq_c : c ^ 2 = 1 ∨ c ^ 2 = -1 :=
    (mul_eq_zero.mp (by linear_combination hc : (c ^ 2 - 1) * (c ^ 2 + 1) = 0)).imp
      sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hsign : c ^ 2 * (-1 : ℂ) ^ (a ⬝ᵥ b).val = 1 ∨ c ^ 2 * (-1 : ℂ) ^ (a ⬝ᵥ b).val = -1 := by
    rcases hsq_c with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℂ (a ⬝ᵥ b).val with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  rcases hsign with h1 | h1
  · exact Units.ext (by simpa [h1] using hsq)
  · exfalso
    have hneg : g * g = -1 := Units.ext (by simpa [h1] using hsq)
    exact hG.2 (hneg ▸ G.mul_mem hg hg)

/-- Every element of a stabilizer group equals its own inverse. -/
theorem IsStabilizerGroup.inv_eq_self (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (hG.mul_self hg)

/-- Every element of a stabilizer group is unitary. -/
theorem IsStabilizerGroup.mem_unitaryGroup (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  obtain ⟨c, hc, a, b, hgc⟩ := hG.1 g hg
  have hstar : star c * c = 1 := by
    rcases (mul_eq_zero.mp (by linear_combination hc : (c ^ 2 - 1) * (c ^ 2 + 1) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left with h | h
    · rcases (mul_eq_zero.mp (by linear_combination h : (c - 1) * (c + 1) = 0)) with h1 | h1
      · rw [sub_eq_zero.mp h1]; simp
      · rw [eq_neg_of_add_eq_zero_left h1]; simp
    · have : (c - Complex.I) * (c + Complex.I) = 0 := by
        calc
          (c - Complex.I) * (c + Complex.I) = c ^ 2 - Complex.I ^ 2 := by ring
          _ = 0 := by rw [h, Complex.I_sq]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · rw [sub_eq_zero.mp h1]; simp
      · rw [eq_neg_of_add_eq_zero_left h1]; simp
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  rw [hgc, star_smul, star_eq_conjTranspose, smul_mul_smul_comm,
    TauCeti.conjTranspose_pauliOp_mul_self, hstar, one_smul]

/-- Every element of a stabilizer group is Hermitian. -/
theorem IsStabilizerGroup.isHermitian (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).IsHermitian := by
  set M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := g.val
  have hunit : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp (hG.mem_unitaryGroup hg)
  have hsq : M * M = 1 := congrArg Units.val (hG.mul_self hg)
  calc
    Mᴴ = Mᴴ * (M * M) := by rw [hsq, Matrix.mul_one]
    _ = (Mᴴ * M) * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [hunit, Matrix.one_mul]

/-- The only scalar multiple of the identity in a stabilizer group is `1`. -/
theorem IsStabilizerGroup.eq_one_of_eq_smul_one (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) {c : ℂ}
    (hc : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • 1) : g = 1 := by
  obtain ⟨c', hc', a, b, hgc'⟩ := hG.1 g hg
  have heq : c' • TauCeti.pauliOp a b = c • TauCeti.pauliOp 0 0 := by
    rw [← hgc', hc, TauCeti.pauliOp_zero_zero]
  obtain ⟨rfl, rfl, rfl⟩ :=
    (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff (by rintro rfl; norm_num at hc')).mp heq
  have hsq : c' ^ 2 = 1 := by
    have hmul : (g.val * g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
      rw [← Units.val_mul, hG.mul_self hg, Units.val_one]
    rw [hc, smul_mul_smul_comm, Matrix.mul_one, ← sq] at hmul
    simpa using congrFun (congrFun hmul 0) 0
  have : (c' - 1) * (c' + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Units.ext (by simp [hc, sub_eq_zero.mp h1])
  · exfalso
    have hneg : g = -1 := Units.ext (by simp [hc, eq_neg_of_add_eq_zero_left h1])
    exact hG.2 (hneg ▸ hg)

/-- If `c • 1` belongs to a stabilizer group, then `c = 1`. -/
theorem IsStabilizerGroup.smul_one_eq_one (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) {c : ℂ}
    (hc : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • 1) : c = 1 := by
  have h1 := hG.eq_one_of_eq_smul_one hg hc
  have h := congrFun (congrFun (hc.symm.trans (congrArg Units.val h1)) 0) 0
  simpa using h

/-- Every stabilizer group is commutative: two anticommuting Pauli operators have commutator
`-1`. -/
theorem IsStabilizerGroup.commute (hG : G.IsStabilizerGroup)
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hh : h ∈ G) :
    Commute g h := by
  obtain ⟨c₁, -, a₁, b₁, hgc⟩ := hG.1 g hg
  obtain ⟨c₂, -, a₂, b₂, hhc⟩ := hG.1 h hh
  have hcomm : ((g * h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
      Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      (-1 : ℂ) ^ (TauCeti.symplecticForm (a₁, b₁) (a₂, b₂)).val •
        ((h * g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
          Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
    simp only [Units.val_mul, hgc, hhc, smul_mul_smul_comm]
    rw [TauCeti.pauliOp_mul_pauliOp_comm, mul_comm c₁ c₂, smul_comm]
  rcases (TauCeti.symplecticForm (a₁, b₁) (a₂, b₂)).eq_zero_or_eq_one with h0 | h1
  · exact Units.ext (by simpa [h0] using hcomm)
  · exfalso
    have hneg : g * h * (h * g)⁻¹ = -1 := by
      apply Units.ext
      have hmul : ((g * h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
          Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
          -((h * g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
            Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
        simpa [h1, ZMod.val_one] using hcomm
      calc
        ((g * h * (h * g)⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
            Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
          = ((g * h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
              Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
              (((h * g)⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
                Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := Units.val_mul _ _
        _ = -(((h * g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
              Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
              (((h * g)⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
                Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) := by rw [hmul, neg_mul]
        _ = -1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact hG.2 (hneg ▸ G.mul_mem (G.mul_mem hg hh) (G.inv_mem (G.mul_mem hh hg)))

/-- The matrices underlying two elements of a stabilizer group commute. -/
theorem IsStabilizerGroup.commute_coe (hG : G.IsStabilizerGroup)
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hh : h ∈ G) :
    Commute (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
      (h : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  (hG.commute hg hh).map (Units.coeHom _)

/-- Two elements of a stabilizer group that are scalar multiples of the same Pauli operator are
equal. -/
theorem IsStabilizerGroup.eq_of_eq_smul_pauliOp (hG : G.IsStabilizerGroup)
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hh : h ∈ G)
    {c d : ℂ} {a b : ι → ZMod 2}
    (hgc : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b)
    (hhd : (h : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = d • TauCeti.pauliOp a b) : g = h := by
  have hmem : g * h⁻¹ ∈ G := G.mul_mem hg (G.inv_mem hh)
  have hval : ((g * h⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
      Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      (c * d * (-1 : ℂ) ^ (a ⬝ᵥ b).val) • 1 := by
    rw [Units.val_mul, hG.inv_eq_self hh, hgc, hhd, smul_mul_smul_comm, TauCeti.pauliOp_mul_self,
      smul_smul]
  exact mul_inv_eq_one.mp (hG.eq_one_of_eq_smul_one hmem hval)

/-- Every stabilizer group is finite: its elements inject into the finite set of Pauli labels. -/
theorem IsStabilizerGroup.finite (hG : G.IsStabilizerGroup) : Finite G := by
  choose coeff _ lab₁ lab₂ hspec using fun g : G ↦ hG.1 g.val g.property
  refine Finite.of_injective (fun g : G ↦ (lab₁ g, lab₂ g)) fun g₁ g₂ heq ↦ Subtype.ext ?_
  obtain ⟨ha, hb⟩ := Prod.mk.inj heq
  exact hG.eq_of_eq_smul_pauliOp g₁.property g₂.property (hspec g₁)
    (by rw [ha, hb]; exact hspec g₂)

/-! ### Stabilizer codes -/

/-- The **stabilizer code** of a subgroup `G` of invertible operators: the subspace of vectors
fixed by every element of `G`. -/
def stabilizerCode (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Submodule ℂ ((ι → ZMod 2) → ℂ) :=
  ⨅ g ∈ G, LinearMap.ker
    ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).mulVecLin - LinearMap.id)

/-- A vector lies in `G.stabilizerCode` exactly when every element of `G` fixes it. -/
@[simp]
theorem mem_stabilizerCode {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ G.stabilizerCode ↔ ∀ g ∈ G, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  simp [stabilizerCode, sub_eq_zero]

/-- The stabilizer code of the trivial subgroup is the whole state space. -/
@[simp]
theorem stabilizerCode_bot :
    (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ).stabilizerCode = ⊤ := by
  ext ψ
  simp

/-- Larger subgroups have smaller stabilizer codes. -/
theorem stabilizerCode_antitone :
    Antitone (stabilizerCode (ι := ι)) := fun _ _ hle _ hψ ↦
  mem_stabilizerCode.mpr fun g hg ↦ mem_stabilizerCode.mp hψ g (hle hg)

/-- The subgroup of invertible operators fixing a given vector. -/
private def fixerSubgroup (ψ : (ι → ZMod 2) → ℂ) :
    Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ where
  carrier := {g | (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Units.val_mul, ← mulVec_mulVec, hh, hg]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    calc
      ((g⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
          Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ
        = ((g⁻¹ : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
            Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ
            ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ) := by rw [hg]
      _ = ((g⁻¹ * g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
            Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ := by rw [mulVec_mulVec, ← Units.val_mul]
      _ = ψ := by simp

/-- The stabilizer code of a generated subgroup consists of the vectors fixed by the
generators. -/
theorem mem_stabilizerCode_closure {s : Set (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ (Subgroup.closure s).stabilizerCode ↔
      ∀ g ∈ s, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  rw [mem_stabilizerCode]
  exact Subgroup.closure_le (fixerSubgroup ψ)

/-- The stabilizer code of `G ⊔ H` is the intersection of the codes of `G` and `H`. -/
@[simp]
theorem stabilizerCode_sup (G H : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    (G ⊔ H).stabilizerCode = G.stabilizerCode ⊓ H.stabilizerCode := by
  ext ψ
  simp only [Submodule.mem_inf, mem_stabilizerCode]
  exact sup_le_iff (a := G) (b := H) (c := fixerSubgroup ψ)

/-- A vector lies in the stabilizer code of `zpowers u` exactly when `u` fixes it. -/
theorem mem_stabilizerCode_zpowers {u : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ (Subgroup.zpowers u).stabilizerCode ↔
      (u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  rw [Subgroup.zpowers_eq_closure, mem_stabilizerCode_closure]
  simp

/-! ### The averaging projection and the dimension formula -/

/-- The averaging operator `|G|⁻¹ ∑_{g ∈ G} g` of a subgroup `G` of invertible operators. When
`G` is a finite subgroup, it is a projection onto `G.stabilizerCode`; when `G` is a stabilizer
group, it is an orthogonal projection. -/
noncomputable def stabilizerProj (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (Nat.card G : ℂ)⁻¹ • ∑ᶠ g : G, (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)

/-- For a `Fintype` subgroup, `G.stabilizerProj` is the finite average
`(Fintype.card G : ℂ)⁻¹ • ∑ g : G, g`. -/
theorem stabilizerProj_eq_sum [Fintype G] :
    G.stabilizerProj =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  rw [stabilizerProj, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

/-- Left multiplication by an element of a finite subgroup fixes `G.stabilizerProj`. -/
theorem mul_stabilizerProj [Finite G] {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * G.stabilizerProj = G.stabilizerProj := by
  let _ := Fintype.ofFinite G
  rw [stabilizerProj_eq_sum, mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : G))
    (fun h : G ↦ (h.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))

/-- Right multiplication by an element of a finite subgroup fixes `G.stabilizerProj`. -/
theorem stabilizerProj_mul [Finite G] {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    G.stabilizerProj * (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = G.stabilizerProj := by
  let _ := Fintype.ofFinite G
  rw [stabilizerProj_eq_sum, smul_mul_assoc, Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : G))
    (fun h : G ↦ (h.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))

/-- For a finite subgroup, `G.stabilizerProj` is idempotent. -/
theorem stabilizerProj_mul_self [Finite G] :
    G.stabilizerProj * G.stabilizerProj = G.stabilizerProj := by
  let _ := Fintype.ofFinite G
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    G.stabilizerProj * G.stabilizerProj
      = (Fintype.card G : ℂ)⁻¹ •
          ∑ g : G, (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * G.stabilizerProj := by
          rw [stabilizerProj_eq_sum (G := G), smul_mul_assoc, Finset.sum_mul,
            ← stabilizerProj_eq_sum (G := G)]
    _ = (Fintype.card G : ℂ)⁻¹ • ∑ _g : G, G.stabilizerProj := by
          congr 1
          exact Finset.sum_congr rfl fun g _ ↦ mul_stabilizerProj g.property
    _ = G.stabilizerProj := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ hcard, one_smul]

/-- For a finite subgroup, `G.stabilizerProj` maps every vector into `G.stabilizerCode`. -/
theorem stabilizerProj_mulVec_mem [Finite G] (ψ : (ι → ZMod 2) → ℂ) :
    G.stabilizerProj *ᵥ ψ ∈ G.stabilizerCode :=
  mem_stabilizerCode.mpr fun g hg ↦ by
    rw [mulVec_mulVec, mul_stabilizerProj hg]

/-- For a finite subgroup, `G.stabilizerProj` fixes every vector in `G.stabilizerCode`. -/
theorem stabilizerProj_mulVec_eq_self [Finite G] {ψ : (ι → ZMod 2) → ℂ}
    (hψ : ψ ∈ G.stabilizerCode) : G.stabilizerProj *ᵥ ψ = ψ := by
  let _ := Fintype.ofFinite G
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [stabilizerProj_eq_sum, smul_mulVec, sum_mulVec]
  simp_rw [mem_stabilizerCode.mp hψ _ (Subtype.prop _)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- For a finite subgroup, `G.stabilizerProj.mulVecLin` is a linear projection onto
`G.stabilizerCode`. -/
theorem isProj_stabilizerProj [Finite G] :
    LinearMap.IsProj G.stabilizerCode G.stabilizerProj.mulVecLin where
  map_mem := stabilizerProj_mulVec_mem
  map_id := fun _ ↦ stabilizerProj_mulVec_eq_self

/-- For a finite subgroup, the range of `G.stabilizerProj.mulVecLin` is `G.stabilizerCode`. -/
theorem range_mulVecLin_stabilizerProj [Finite G] :
    LinearMap.range G.stabilizerProj.mulVecLin = G.stabilizerCode :=
  isProj_stabilizerProj.range

/-- For a finite subgroup, the trace of `G.stabilizerProj` equals `dim (G.stabilizerCode)`. -/
theorem trace_stabilizerProj_eq_finrank [Finite G] :
    G.stabilizerProj.trace = (Module.finrank ℂ G.stabilizerCode : ℂ) := by
  rw [← Matrix.trace_mulVecLin_eq]
  exact isProj_stabilizerProj.trace

/-- For a stabilizer group, `G.stabilizerProj` is Hermitian. -/
theorem IsStabilizerGroup.conjTranspose_stabilizerProj (hG : G.IsStabilizerGroup) :
    G.stabilizerProjᴴ = G.stabilizerProj := by
  have : Finite G := hG.finite
  let _ := Fintype.ofFinite G
  rw [stabilizerProj_eq_sum, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun g _ ↦ hG.isHermitian g.property

/-- For a stabilizer group, `G.stabilizerProj` is an orthogonal projection onto
`G.stabilizerCode`. -/
theorem IsStabilizerGroup.isStarProjection_stabilizerProj (hG : G.IsStabilizerGroup) :
    IsStarProjection G.stabilizerProj := by
  have : Finite G := hG.finite
  exact ⟨stabilizerProj_mul_self, hG.conjTranspose_stabilizerProj⟩

/-- The trace of the averaging projection of a stabilizer group is `2 ^ |ι| / |G|`. -/
theorem IsStabilizerGroup.trace_stabilizerProj (hG : G.IsStabilizerGroup) :
    G.stabilizerProj.trace = (2 ^ Fintype.card ι : ℂ) / Nat.card G := by
  have : Finite G := hG.finite
  let _ := Fintype.ofFinite G
  rw [stabilizerProj_eq_sum, trace_smul, trace_sum, Nat.card_eq_fintype_card,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [Finset.sum_eq_single (1 : G)]
  · simp [Matrix.trace_one, ZMod.card]
  · intro g _ hg1
    obtain ⟨c, -, a, b, hgc⟩ := hG.1 g.val g.property
    have hne : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ by
      have : (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • 1 := by
        simpa [ha, hb] using hgc
      exact hg1 (Subtype.ext (hG.eq_one_of_eq_smul_one g.property this))
    simp [hgc, TauCeti.trace_pauliOp, hne]
  · simp

/-- **The dimension formula for stabilizer codes**: for a stabilizer group `G` on qubits indexed
by `ι`, `dim (G.stabilizerCode) * |G| = 2 ^ |ι|`. -/
theorem IsStabilizerGroup.finrank_stabilizerCode_mul_natCard (hG : G.IsStabilizerGroup) :
    Module.finrank ℂ G.stabilizerCode * Nat.card G = 2 ^ Fintype.card ι := by
  have : Finite G := hG.finite
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := trace_stabilizerProj_eq_finrank (G := G).symm.trans hG.trace_stabilizerProj
  have h' : (Module.finrank ℂ G.stabilizerCode : ℂ) * Nat.card G = 2 ^ Fintype.card ι := by
    field_simp [hcard] at h
    exact h
  exact_mod_cast h'

/-- Every stabilizer code has positive dimension. -/
theorem IsStabilizerGroup.finrank_stabilizerCode_pos (hG : G.IsStabilizerGroup) :
    0 < Module.finrank ℂ G.stabilizerCode := by
  have h := hG.finrank_stabilizerCode_mul_natCard
  have hpos : 0 < 2 ^ Fintype.card ι := by positivity
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Every stabilizer code is nonzero. -/
theorem IsStabilizerGroup.stabilizerCode_ne_bot (hG : G.IsStabilizerGroup) :
    G.stabilizerCode ≠ ⊥ := by
  intro h
  have := hG.finrank_stabilizerCode_pos
  rw [h, finrank_bot] at this
  exact lt_irrefl 0 this

end Subgroup
