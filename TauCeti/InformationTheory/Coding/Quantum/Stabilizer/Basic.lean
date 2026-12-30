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
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfGL.Invariants
import TauCeti.RepresentationTheory.Stabilizer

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

* `Subgroup.IsStabilizerGroup`: the predicate that a subgroup of invertible operators is a
  stabilizer group.
* `Subgroup.stabilizerCode`: the subspace of vectors fixed by every element of `G`.
* `Subgroup.stabilizerProj`: the averaging operator `|G|⁻¹ ∑_{g ∈ G} g`.

## Main results

* `Subgroup.IsStabilizerGroup.mul_self`, `Subgroup.IsStabilizerGroup.inv_eq_self`,
  `Subgroup.IsStabilizerGroup.mem_unitaryGroup`, `Subgroup.IsStabilizerGroup.isHermitian`:
  every element of a stabilizer group is a Hermitian unitary involution.
* `Subgroup.IsStabilizerGroup.commute`: every stabilizer group is commutative.
* `Subgroup.IsStabilizerGroup.pauliLabelEmbedding`,
  `Subgroup.IsStabilizerGroup.exists_eq_smul_pauliOp_pauliLabelEmbedding`,
  `Subgroup.IsStabilizerGroup.pauliLabelEmbedding_eq_iff`,
  `Subgroup.IsStabilizerGroup.pauliLabelEmbedding_one`,
  `Subgroup.IsStabilizerGroup.pauliLabelEmbedding_mul`,
  `Subgroup.IsStabilizerGroup.eq_of_eq_smul_pauliOp`, `Subgroup.IsStabilizerGroup.finite`:
  elements of a stabilizer group are determined by their Pauli labels, so `G` is finite.
* `Subgroup.IsStabilizerGroup.isStarProjection_stabilizerProj`: `G.stabilizerProj` is an
  orthogonal projection (Hermitian and idempotent); its range is `G.stabilizerCode` by
  `Subgroup.range_mulVecLin_stabilizerProj`.
* `Subgroup.IsStabilizerGroup.finrank_stabilizerCode_mul_natCard`:
  `dim (G.stabilizerCode) * Nat.card G = 2 ^ Fintype.card ι`.

## References

* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3, Theorem 5;
  arXiv:0904.2557.
-/

public section

open Matrix Module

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
    sq_eq_one_iff.mp (by rw [← pow_mul]; exact hc)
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
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hc (by decide),
      Complex.ofReal_one, one_pow]
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  rw [hgc, star_smul, star_eq_conjTranspose, smul_mul_smul_comm,
    TauCeti.conjTranspose_pauliOp_mul_self, hstar, one_smul]

/-- Every element of a stabilizer group is Hermitian. -/
theorem IsStabilizerGroup.isHermitian (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).IsHermitian := by
  have hunit : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ * g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (hG.mem_unitaryGroup hg)
  have hsq : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * g = 1 :=
    congrArg Units.val (hG.mul_self hg)
  exact (Units.mul_left_inj g).mp (hunit.trans hsq.symm)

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
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact Units.ext (by simp [hc])
  · exfalso
    have hneg : g = -1 := Units.ext (by simp [hc])
    exact hG.2 (hneg ▸ hg)

/-- If `c • 1` belongs to a stabilizer group, then `c = 1`. -/
theorem IsStabilizerGroup.scalar_eq_one_of_eq_smul_one (hG : G.IsStabilizerGroup)
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) {c : ℂ}
    (hc : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • 1) : c = 1 := by
  have h1 := hG.eq_one_of_eq_smul_one hg hc
  have h := congrFun (congrFun (hc.symm.trans (congrArg Units.val h1)) 0) 0
  simpa using h

/-- Every stabilizer group is commutative. -/
theorem IsStabilizerGroup.commute (hG : G.IsStabilizerGroup)
    {g h : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) (hh : h ∈ G) :
    Commute g h :=
  Units.ext (((hG.isHermitian hg).commute_iff (hG.isHermitian hh)).mpr
    (by rw [← Units.val_mul]; exact hG.isHermitian (G.mul_mem hg hh)))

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

/-- The canonical injection sending each element of a stabilizer group to its Pauli label
`(a, b)`. -/
noncomputable def IsStabilizerGroup.pauliLabelEmbedding (hG : G.IsStabilizerGroup) :
    G ↪ (ι → ZMod 2) × (ι → ZMod 2) where
  toFun g :=
    let h := (isStabilizerGroup_iff.mp hG).1 g.val g.property
    ((h.choose_spec.2).choose, (h.choose_spec.2).choose_spec.choose)
  inj' g₁ g₂ heq := by
    have hop := congrArg (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ TauCeti.pauliOp p.1 p.2) heq
    have hs₁ := ((isStabilizerGroup_iff.mp hG).1 g₁.val g₁.property)
      |>.choose_spec.2.choose_spec.choose_spec
    have hs₂ := ((isStabilizerGroup_iff.mp hG).1 g₂.val g₂.property)
      |>.choose_spec.2.choose_spec.choose_spec
    exact Subtype.ext (hG.eq_of_eq_smul_pauliOp g₁.property g₂.property hs₁ (hop ▸ hs₂))

/-- Each element of a stabilizer group is a scalar multiple of the Pauli operator indexed by its
image under `Subgroup.IsStabilizerGroup.pauliLabelEmbedding`. -/
theorem IsStabilizerGroup.exists_eq_smul_pauliOp_pauliLabelEmbedding (hG : G.IsStabilizerGroup)
    (g : G) :
    ∃ c : ℂ, (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      c • TauCeti.pauliOp (hG.pauliLabelEmbedding g).1 (hG.pauliLabelEmbedding g).2 :=
  ⟨((isStabilizerGroup_iff.mp hG).1 g.val g.property).choose,
    ((isStabilizerGroup_iff.mp hG).1 g.val g.property).choose_spec.2.choose_spec.choose_spec⟩

/-- The Pauli label of an element of a stabilizer group is `(a, b)` if and only if it is a scalar
multiple of `TauCeti.pauliOp a b`. -/
theorem IsStabilizerGroup.pauliLabelEmbedding_eq_iff (hG : G.IsStabilizerGroup)
    (g : G) {a b : ι → ZMod 2} :
    hG.pauliLabelEmbedding g = (a, b) ↔
      ∃ c : ℂ, (g.val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b := by
  constructor
  · intro h
    simpa [h] using hG.exists_eq_smul_pauliOp_pauliLabelEmbedding g
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := hG.exists_eq_smul_pauliOp_pauliLabelEmbedding g
    have hne : c' ≠ 0 := left_ne_zero_of_smul (hc' ▸ g.val.ne_zero)
    obtain ⟨-, ha, hb⟩ :=
      (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff hne).mp (hc'.symm.trans hc)
    exact Prod.ext ha hb

/-- The Pauli label of the identity element of a stabilizer group is `0`. -/
@[simp]
theorem IsStabilizerGroup.pauliLabelEmbedding_one (hG : G.IsStabilizerGroup) :
    hG.pauliLabelEmbedding 1 = 0 :=
  (hG.pauliLabelEmbedding_eq_iff 1).mpr ⟨1, by simp⟩

/-- `Subgroup.IsStabilizerGroup.pauliLabelEmbedding` is additive under multiplication. -/
theorem IsStabilizerGroup.pauliLabelEmbedding_mul (hG : G.IsStabilizerGroup) (g h : G) :
    hG.pauliLabelEmbedding (g * h) =
      hG.pauliLabelEmbedding g + hG.pauliLabelEmbedding h := by
  obtain ⟨c, hc⟩ := hG.exists_eq_smul_pauliOp_pauliLabelEmbedding g
  obtain ⟨d, hd⟩ := hG.exists_eq_smul_pauliOp_pauliLabelEmbedding h
  refine (hG.pauliLabelEmbedding_eq_iff (g * h)).mpr
    ⟨c * d * (-1 : ℂ) ^ ((hG.pauliLabelEmbedding g).2 ⬝ᵥ (hG.pauliLabelEmbedding h).1).val, ?_⟩
  rw [Subgroup.coe_mul, Units.val_mul, hc, hd, smul_mul_smul_comm, TauCeti.pauliOp_mul_pauliOp,
    smul_smul]

/-- Every stabilizer group is finite: its elements inject into the finite set of Pauli labels. -/
theorem IsStabilizerGroup.finite (hG : G.IsStabilizerGroup) : Finite G :=
  Finite.of_injective _ hG.pauliLabelEmbedding.injective

/-! ### Stabilizer codes -/

/-- The **stabilizer code** of a subgroup `G` of invertible operators: the subspace of vectors
fixed by every element of `G`. -/
noncomputable def stabilizerCode (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Submodule ℂ ((ι → ZMod 2) → ℂ) :=
  (Representation.ofGL G.subtype).invariants

/-- A vector lies in `G.stabilizerCode` exactly when every element of `G` fixes it. -/
@[simp]
theorem mem_stabilizerCode {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ G.stabilizerCode ↔ ∀ g ∈ G, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  rw [stabilizerCode, Representation.mem_invariants_ofGL, Subtype.forall]
  simp only [Subgroup.subtype_apply]

/-- The stabilizer code of the trivial subgroup is the whole state space. -/
@[simp]
theorem stabilizerCode_bot :
    (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ).stabilizerCode = ⊤ := by
  ext ψ
  simp

/-- Larger subgroups have smaller stabilizer codes. -/
theorem stabilizerCode_antitone :
    Antitone (stabilizerCode (ι := ι)) := by
  intro G H hle
  have h := (Representation.ofGL
    (MonoidHom.id (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)).invariants_comp_subtype_antitone hle
  simpa only [stabilizerCode, ← Representation.ofGL_comp, MonoidHom.id_comp] using h

private theorem mem_mulActionStabilizer_iff {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    {ψ : (ι → ZMod 2) → ℂ} :
    g ∈ MulAction.stabilizer (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ ψ ↔
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  rw [MulAction.mem_stabilizer_iff, Units.smul_def, Matrix.smul_eq_mulVec]

private theorem mem_stabilizerCode_iff_le_mulActionStabilizer {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ G.stabilizerCode ↔
      G ≤ MulAction.stabilizer (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ ψ := by
  simp only [mem_stabilizerCode, le_iff_mem_imp_mem, mem_mulActionStabilizer_iff]

/-- The stabilizer code of a generated subgroup consists of the vectors fixed by the
generators. -/
theorem mem_stabilizerCode_closure {s : Set (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    {ψ : (ι → ZMod 2) → ℂ} :
    ψ ∈ (Subgroup.closure s).stabilizerCode ↔
      ∀ g ∈ s, (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ = ψ := by
  rw [mem_stabilizerCode_iff_le_mulActionStabilizer, Subgroup.closure_le]
  simp only [Set.subset_def, SetLike.mem_coe, mem_mulActionStabilizer_iff]

/-- The stabilizer code of `G ⊔ H` is the intersection of the codes of `G` and `H`. -/
@[simp]
theorem stabilizerCode_sup (G H : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    (G ⊔ H).stabilizerCode = G.stabilizerCode ⊓ H.stabilizerCode := by
  ext ψ
  simp only [Submodule.mem_inf, mem_stabilizerCode_iff_le_mulActionStabilizer, sup_le_iff]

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

private theorem mulVecLin_stabilizerProj_eq_averageMap [Fintype G]
    [Invertible (Fintype.card G : ℂ)] :
    G.stabilizerProj.mulVecLin = (Representation.ofGL G.subtype).averageMap :=
  LinearMap.ext fun ψ ↦ funext fun s ↦ by
    rw [Matrix.mulVecLin_apply, stabilizerProj_eq_sum, smul_mulVec, sum_mulVec,
      Representation.averageMap_apply, invOf_eq_inv]
    simp [Representation.ofGL_apply]

/-- For a finite subgroup, `G.stabilizerProj.mulVecLin` is a linear projection onto
`G.stabilizerCode`. -/
theorem isProj_stabilizerProj [Finite G] :
    LinearMap.IsProj G.stabilizerCode G.stabilizerProj.mulVecLin := by
  let _ := Fintype.ofFinite G
  let _ : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mulVecLin_stabilizerProj_eq_averageMap, stabilizerCode]
  exact (Representation.ofGL G.subtype).isProj_averageMap

/-- For a finite subgroup, `G.stabilizerProj` maps every vector into `G.stabilizerCode`. -/
theorem stabilizerProj_mulVec_mem [Finite G] (ψ : (ι → ZMod 2) → ℂ) :
    G.stabilizerProj *ᵥ ψ ∈ G.stabilizerCode :=
  isProj_stabilizerProj.map_mem ψ

/-- For a finite subgroup, `G.stabilizerProj` fixes every vector in `G.stabilizerCode`. -/
theorem stabilizerProj_mulVec_eq_self [Finite G] {ψ : (ι → ZMod 2) → ℂ}
    (hψ : ψ ∈ G.stabilizerCode) : G.stabilizerProj *ᵥ ψ = ψ :=
  isProj_stabilizerProj.map_id ψ hψ

/-- Left multiplication by an element of a finite subgroup fixes `G.stabilizerProj`. -/
theorem mul_stabilizerProj [Finite G] {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * G.stabilizerProj = G.stabilizerProj :=
  Matrix.mulVecLin_injective <| LinearMap.ext fun ψ ↦ by
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact mem_stabilizerCode.mp (stabilizerProj_mulVec_mem ψ) g hg

/-- Right multiplication by an element of a finite subgroup fixes `G.stabilizerProj`. -/
theorem stabilizerProj_mul [Finite G] {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} (hg : g ∈ G) :
    G.stabilizerProj * (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = G.stabilizerProj := by
  let _ := Fintype.ofFinite G
  let _ : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine Matrix.mulVecLin_injective ?_
  rw [Matrix.mulVecLin_mul, mulVecLin_stabilizerProj_eq_averageMap,
    show (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).mulVecLin =
      (Representation.ofGL G.subtype) ⟨g, hg⟩ by
      rw [Representation.ofGL_apply, Matrix.toLin'_apply', Subgroup.subtype_apply]]
  exact (Representation.ofGL G.subtype).averageMap_comp_ρ ⟨g, hg⟩

/-- For a finite subgroup, `G.stabilizerProj` is idempotent. -/
theorem stabilizerProj_mul_self [Finite G] :
    G.stabilizerProj * G.stabilizerProj = G.stabilizerProj :=
  Matrix.mulVecLin_injective <| by
    rw [Matrix.mulVecLin_mul, ← Module.End.mul_eq_comp]
    exact isProj_stabilizerProj.isIdempotentElem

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

/-- For a stabilizer group, `G.stabilizerProj` is an orthogonal projection (Hermitian and
idempotent); its range is `G.stabilizerCode` by `Subgroup.range_mulVecLin_stabilizerProj`. -/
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
