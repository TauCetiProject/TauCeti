/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.ENat.Lattice
import TauCeti.Data.ENat.Lattice

/-!
# Branch complexes

A **branch complex** `TauCeti.BranchComplex` is a contravariant functor from the category of finite
sets and injections (`Fin m ↪ Fin n`) to types. In the geometric example, the rank-`n` cells
index connected components of the space of ordered `n`-tuples of branches. An injection induces
restriction by forgetting branches. In particular, `Equiv.Perm (Fin n)` acts on rank-`n`
cells, with stabilizer `BranchComplex.stabilizer c`.

A branch complex is an **augmented symmetric Δ-complex** in the sense of Chan, Galatius, and Payne
(§3.2). Their indexing category includes `[-1] = ∅`. Their `p`-simplices are `B.cell (p + 1)`
for `p ≥ 0`, and the augmentation `B.cell 0` indexes the vertices of the cone complex.

This module provides the combinatorial API: branch complexes, stabilizers, morphisms
`BranchComplex.Hom`, and the dimension invariants `coneDim` and `dualDim` (including the
empty-divisor characterizations `dualDim_eq_bot_iff_coneDim_nonpos` and `coneDim_eq_zero_iff`).
The weighted coend construction and its topological realizations live in
`TauCeti.AlgebraicTopology.BranchComplex.Coend` and
`TauCeti.AlgebraicTopology.BranchComplex.Realization`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, *Tropical curves, graph complexes, and top weight cohomology of
  ℳ_g*, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

namespace BranchComplex

/-- The category of finite sets `Fin n` and injections `Fin m ↪ Fin n`. -/
@[ext]
structure FinInj : Type where
  /-- Cardinality of the finite set `Fin len`. -/
  len : ℕ

instance : CategoryTheory.SmallCategory FinInj where
  Hom m n := Fin m.len ↪ Fin n.len
  id m := Function.Embedding.refl (Fin m.len)
  comp f g := f.trans g
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end BranchComplex

/-- An augmented symmetric Δ-complex, given by a contravariant functor on finite sets and
injections, including the empty set. -/
abbrev BranchComplex.{u} := BranchComplex.FinInjᵒᵖ ⥤ Type u

namespace BranchComplex

/-- The type of rank-`n` cells of a branch complex. -/
abbrev cell (B : BranchComplex.{u}) (n : ℕ) : Type u := B.obj (op ⟨n⟩)

/-- Restriction along an injection `Fin m ↪ Fin n`. -/
abbrev restrict (B : BranchComplex.{u}) {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) :
    B.cell m :=
  B.map (Quiver.Hom.op (X := ⟨m⟩) (Y := ⟨n⟩) f) c

/-- Restricting along the identity leaves the cell unchanged. -/
@[simp] theorem restrict_id (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) :
    B.restrict (Function.Embedding.refl (Fin n)) c = c := by
  have h := CategoryTheory.Functor.map_id B (op (⟨n⟩ : FinInj))
  exact congr($h c)

/-- Restricting along a composite is successive restriction. -/
@[simp] theorem restrict_comp (B : BranchComplex.{u}) {k m n : ℕ}
    (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) (c : B.cell n) :
    B.restrict (f.trans g) c = B.restrict f (B.restrict g c) := by
  have h := CategoryTheory.Functor.map_comp B
    (Quiver.Hom.op (X := (⟨m⟩ : FinInj)) (Y := (⟨n⟩ : FinInj)) g)
    (Quiver.Hom.op (X := (⟨k⟩ : FinInj)) (Y := (⟨m⟩ : FinInj)) f)
  exact congr($h c)

variable {B : BranchComplex.{u}}

/-- Restricting along an equivalence and its inverse recovers the original cell. -/
@[simp]
theorem restrict_equiv_symm_restrict_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell n) :
    B.restrict e.symm.toEmbedding (B.restrict e.toEmbedding c) = c := by
  rw [← B.restrict_comp, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    B.restrict_id]

/-- Restricting along an inverse equivalence and the equivalence recovers the original cell. -/
@[simp]
theorem restrict_equiv_restrict_equiv_symm {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell m) :
    B.restrict e.toEmbedding (B.restrict e.symm.toEmbedding c) = c :=
  restrict_equiv_symm_restrict_equiv e.symm c

/-- Permutations act on cells by restriction along the inverse permutation. -/
instance (B : BranchComplex.{u}) (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (B.cell n) where
  smul σ c := B.restrict (σ⁻¹).toEmbedding c
  one_smul c := B.restrict_id c
  mul_smul σ τ c := by
    -- Unfold the action being defined so the two restrictions can be compared using composition.
    change B.restrict ((σ * τ)⁻¹ : Equiv.Perm (Fin n)).toEmbedding c =
      B.restrict (σ⁻¹).toEmbedding (B.restrict (τ⁻¹).toEmbedding c)
    rw [mul_inv_rev, Equiv.Perm.mul_def, Equiv.trans_toEmbedding, B.restrict_comp]

/-- A permutation acts on a cell by restriction along its inverse. -/
@[simp]
theorem smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : B.cell n) :
    σ • c = B.restrict (σ⁻¹).toEmbedding c := rfl

/-- The stabilizer subgroup in `Equiv.Perm (Fin n)` of an `n`-cell `c`. -/
def stabilizer (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  MulAction.stabilizer _ c

/-- Membership in the stabilizer of a cell means fixing that cell under restriction. -/
@[simp]
theorem mem_stabilizer_iff {n : ℕ} (c : B.cell n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ B.stabilizer c ↔ B.restrict σ.toEmbedding c = c := by
  rw [stabilizer, ← inv_mem_iff, MulAction.mem_stabilizer_iff, smul_def, inv_inv]

/-- A morphism of branch complexes is a natural family of cell maps, allowing the two complexes
to have cells in different universes. -/
@[ext]
structure Hom (B₁ : BranchComplex.{u}) (B₂ : BranchComplex.{v}) where
  /-- The component map on `n`-cells. -/
  toFun : ∀ {n : ℕ}, B₁.cell n → B₂.cell n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  toFun_restrict : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B₁.cell n),
    toFun (B₁.restrict f c) = B₂.restrict f (toFun c)

attribute [simp] Hom.toFun_restrict

namespace Hom

/-- Regard a natural transformation between branch complexes in the same universe as a
branch complex morphism. -/
def ofNatTrans {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) : Hom B₁ B₂ where
  toFun {n} := φ.app (op ⟨n⟩)
  toFun_restrict {m n} f c :=
    φ.naturality_apply (Quiver.Hom.op (X := (⟨m⟩ : FinInj)) (Y := (⟨n⟩ : FinInj)) f) c

/-- On cells, `ofNatTrans` evaluates the corresponding component of the natural transformation. -/
@[simp]
theorem ofNatTrans_toFun {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) {n : ℕ} (c : B₁.cell n) :
    (ofNatTrans φ).toFun c = φ.app (op ⟨n⟩) c := by rfl

/-- The identity morphism of a branch complex. -/
def id (B : BranchComplex.{u}) : Hom B B where toFun c := c; toFun_restrict _ _ := rfl

/-- Composition of morphisms of branch complexes. -/
def comp {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} {B₃ : BranchComplex.{w}}
    (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) : Hom B₁ B₃ where
  toFun c := ψ.toFun (φ.toFun c)
  toFun_restrict f c := by rw [φ.toFun_restrict, ψ.toFun_restrict]

/-- The identity morphism acts as the identity on cells. -/
@[simp] theorem id_toFun {n : ℕ} (c : B.cell n) : (Hom.id B).toFun c = c := by rfl

/-- Composition acts by composing the cell maps. -/
@[simp] theorem comp_toFun {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}}
    {B₃ : BranchComplex.{w}} (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) {n : ℕ} (c : B₁.cell n) :
    (ψ.comp φ).toFun c = ψ.toFun (φ.toFun c) := by rfl

/-- The identity natural transformation gives the identity branch complex morphism. -/
@[simp] theorem ofNatTrans_id (B : BranchComplex.{u}) : ofNatTrans (𝟙 B) = id B := by
  ext
  rfl

/-- The composite natural transformation gives the composite branch complex morphism. -/
@[simp] theorem ofNatTrans_comp {B₁ B₂ B₃ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) :
    ofNatTrans (φ ≫ ψ) = (ofNatTrans ψ).comp (ofNatTrans φ) := by
  ext
  rfl

/-- Left identity for branch complex morphisms. -/
@[simp] theorem id_comp {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} (φ : Hom B₁ B₂) :
    (Hom.id B₂).comp φ = φ := by ext; rfl

/-- Right identity for branch complex morphisms. -/
@[simp] theorem comp_id {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} (φ : Hom B₁ B₂) :
    φ.comp (Hom.id B₁) = φ := by ext; rfl

/-- Associativity of composition for branch complex morphisms. -/
@[simp] theorem comp_assoc {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}}
    {B₃ : BranchComplex.{w}} {B₄ : BranchComplex.{u'}}
    (χ : Hom B₃ B₄) (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext; rfl

end Hom

/-- The dimension of `Σ(B)`: supremum of `n` over nonempty `B.cell n`, or `⊥`. -/
noncomputable def coneDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell n)), (n : WithBot ℕ∞)

/-- The dimension of `𝒟(B)`: supremum of `n` over nonempty `B.cell (n + 1)`, or `⊥`. -/
noncomputable def dualDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell (n + 1))), (n : WithBot ℕ∞)

/-- Any rank with a nonempty cell bounds `coneDim` from below. -/
theorem le_coneDim {n : ℕ} (h : Nonempty (B.cell n)) : (n : WithBot ℕ∞) ≤ B.coneDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell n)) ↦ (n : WithBot ℕ∞)) n h

/-- Characterization of upper bounds on `coneDim`. -/
theorem coneDim_le_iff {d : WithBot ℕ∞} :
    B.coneDim ≤ d ↔ ∀ n, Nonempty (B.cell n) → (n : WithBot ℕ∞) ≤ d := by
  simp only [coneDim, iSup_le_iff]

/-- `coneDim` is `⊥` iff every cell type is empty. -/
theorem coneDim_eq_bot_iff : B.coneDim = ⊥ ↔ ∀ n, IsEmpty (B.cell n) := by
  simp only [coneDim, iSup_eq_bot, WithBot.natCast_ne_bot, imp_false, not_nonempty_iff]

/-- Any positive rank `n + 1` with a nonempty cell bounds `dualDim` from below by `n`. -/
theorem le_dualDim {n : ℕ} (h : Nonempty (B.cell (n + 1))) : (n : WithBot ℕ∞) ≤ B.dualDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell (n + 1))) ↦ (n : WithBot ℕ∞)) n h

/-- Characterization of upper bounds on `dualDim`. -/
theorem dualDim_le_iff {d : WithBot ℕ∞} :
    B.dualDim ≤ d ↔ ∀ n, Nonempty (B.cell (n + 1)) → (n : WithBot ℕ∞) ≤ d := by
  simp only [dualDim, iSup_le_iff]

/-- `dualDim` is `⊥` iff every positive-rank cell type is empty. -/
theorem dualDim_eq_bot_iff : B.dualDim = ⊥ ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  simp only [dualDim, iSup_eq_bot, WithBot.natCast_ne_bot, imp_false, not_nonempty_iff]

/-- `dualDim` is `⊥` iff `coneDim ≤ 0` (covering both empty divisors and empty complexes). -/
theorem dualDim_eq_bot_iff_coneDim_nonpos : B.dualDim = ⊥ ↔ B.coneDim ≤ 0 := by
  rw [dualDim_eq_bot_iff, coneDim_le_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ not_nonempty_iff.mp fun hn ↦ ?_⟩
  · cases n with
    | zero => rfl
    | succ k => exact absurd hn (not_nonempty_iff.mpr (h k))
  · have hle := h (n + 1) hn
    simp at hle

/-- `coneDim` equals `0` iff there is a `0`-cell and no cell of positive rank (the empty-divisor
regime). -/
theorem coneDim_eq_zero_iff :
    B.coneDim = 0 ↔ Nonempty (B.cell 0) ∧ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, hpos⟩ ↦ ?_⟩
  · by_contra h0
    have hempty : ∀ n, IsEmpty (B.cell n) := fun n ↦ match n with
      | 0 => not_nonempty_iff.mp h0
      | k + 1 => dualDim_eq_bot_iff.mp (dualDim_eq_bot_iff_coneDim_nonpos.mpr h.le) k
    exact (WithBot.bot_ne_zero : (⊥ : WithBot ℕ∞) ≠ 0)
      ((coneDim_eq_bot_iff.mpr hempty).symm.trans h)
  · exact dualDim_eq_bot_iff.mp (dualDim_eq_bot_iff_coneDim_nonpos.mpr h.le)
  · exact le_antisymm (dualDim_eq_bot_iff_coneDim_nonpos.mp (dualDim_eq_bot_iff.mpr hpos))
      (le_coneDim h0)

/-- `coneDim` is strictly positive iff `B` has a cell of positive rank. -/
theorem coneDim_pos_iff : 0 < B.coneDim ↔ ∃ n, Nonempty (B.cell (n + 1)) := by
  rw [← not_iff_not, not_lt, not_exists]
  simpa only [not_nonempty_iff] using
    dualDim_eq_bot_iff_coneDim_nonpos.symm.trans dualDim_eq_bot_iff

/-- When `B` has a cell of positive rank, `dim 𝒟(B) + 1 = dim Σ(B)`. -/
theorem dualDim_add_one_eq_coneDim (h : ∃ n, Nonempty (B.cell (n + 1))) :
    B.dualDim + 1 = B.coneDim := by
  rw [add_comm, dualDim, WithBot.add_iSup_enat]
  refine le_antisymm (iSup_le fun n ↦ ?_) (coneDim_le_iff.mpr fun m hm ↦ ?_)
  · rw [WithBot.add_iSup_enat]
    exact iSup_le fun hn ↦ by simpa [add_comm] using le_coneDim hn
  · cases m with
    | zero =>
      obtain ⟨n₀, hn₀⟩ := h
      have hle : (0 : WithBot ℕ∞) ≤ ((n₀ + 1 : ℕ) : WithBot ℕ∞) :=
        WithBot.coe_nonneg.mpr zero_le
      exact hle.trans (le_iSup_of_le n₀ (by simp [hn₀, add_comm]))
    | succ k =>
      exact le_iSup_of_le k (by simp [hm, add_comm])

end BranchComplex

end TauCeti
