/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ENat.Lattice
import TauCeti.Data.ENat.Lattice

/-!
# Branch complexes

A **branch complex** `TauCeti.BranchComplex` is a contravariant functor from the category of finite
sets and injections (`Fin m ↪ Fin n`) to types: it assigns to each `n : ℕ` a type of `n`-tuples
of branches and to each injection `Fin m ↪ Fin n` the map forgetting the remaining branches. In
particular, `Equiv.Perm (Fin n)` acts on `n`-cells, with stabilizer `BranchComplex.stabilizer c`.

In the terminology of Chan, Galatius, and Payne, a branch complex is a **symmetric Δ-complex**
with rank shifted by one: their `p`-simplices correspond to `B.cell (p + 1)` and their
`[-1]`-cells to `B.cell 0`.

This module provides the combinatorial API: branch complexes, stabilizers, morphisms
`BranchComplex.Hom`, and the dimension invariants `coneDim` and `dualDim` (including the
empty-divisor characterizations `dualDim_eq_bot_iff_coneDim_le_zero` and `coneDim_eq_zero_iff`).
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

namespace TauCeti

/-- A **branch complex**: a contravariant functor from finite sets and injections `Fin m ↪ Fin n`
to types (equivalently, a symmetric Δ-complex with rank shifted by one). -/
structure BranchComplex.{u} where
  /-- The type of `n`-tuples of branches. -/
  cell : ℕ → Type u
  /-- Restriction along an injection `Fin m ↪ Fin n`. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → cell n → cell m
  /-- Functoriality on identity embeddings. -/
  map_id : ∀ {n : ℕ} (c : cell n), map (Function.Embedding.refl (Fin n)) c = c
  /-- Functoriality on composition of embeddings. -/
  map_comp : ∀ {k m n : ℕ} (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) (c : cell n),
    map (f.trans g) c = map f (map g c)

attribute [simp] BranchComplex.map_id BranchComplex.map_comp

namespace BranchComplex

variable {B : BranchComplex.{u}}

/-- Restricting along an equivalence and its inverse recovers the original cell. -/
@[simp]
theorem map_equiv_symm_map_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell n) :
    B.map e.symm.toEmbedding (B.map e.toEmbedding c) = c := by
  rw [← B.map_comp]
  have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl (Fin n) := by
    ext i; simp
  rw [h, B.map_id]

/-- Restricting along an inverse equivalence and the equivalence recovers the original cell. -/
@[simp]
theorem map_equiv_map_equiv_symm {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell m) :
    B.map e.toEmbedding (B.map e.symm.toEmbedding c) = c :=
  map_equiv_symm_map_equiv e.symm c

/-- The stabilizer subgroup in `Equiv.Perm (Fin n)` of an `n`-cell `c`. -/
def stabilizer (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | B.map σ.toEmbedding c = c}
  one_mem' := B.map_id c
  mul_mem' {σ τ} hσ hτ := by
    have hmul : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext i; rfl
    rw [Set.mem_ofPred_eq, hmul, B.map_comp, hσ, hτ]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq]
    conv_lhs => rw [← hσ]
    exact map_equiv_symm_map_equiv σ c

/-- Membership in the stabilizer of a cell means fixing that cell under restriction. -/
@[simp]
theorem mem_stabilizer_iff {n : ℕ} (c : B.cell n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ B.stabilizer c ↔ B.map σ.toEmbedding c = c :=
  Iff.rfl

/-- A morphism of branch complexes is a natural transformation of contravariant functors. -/
@[ext]
structure Hom (B₁ : BranchComplex.{u}) (B₂ : BranchComplex.{v}) where
  /-- The component map on `n`-cells. -/
  toFun : ∀ {n : ℕ}, B₁.cell n → B₂.cell n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  map_toFun : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B₁.cell n),
    toFun (B₁.map f c) = B₂.map f (toFun c)

attribute [simp] Hom.map_toFun

namespace Hom

/-- The identity morphism of a branch complex. -/
@[expose] def id (B : BranchComplex.{u}) : Hom B B where toFun c := c; map_toFun _ _ := rfl

/-- Composition of morphisms of branch complexes. -/
@[expose] def comp {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} {B₃ : BranchComplex.{w}}
    (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) : Hom B₁ B₃ where
  toFun c := ψ.toFun (φ.toFun c)
  map_toFun f c := by rw [φ.map_toFun, ψ.map_toFun]

/-- The identity morphism acts as the identity on cells. -/
@[simp] theorem id_toFun {n : ℕ} (c : B.cell n) : (Hom.id B).toFun c = c := by rfl

/-- Composition acts by composing the cell maps. -/
@[simp] theorem comp_toFun {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}}
    {B₃ : BranchComplex.{w}} (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) {n : ℕ} (c : B₁.cell n) :
    (ψ.comp φ).toFun c = ψ.toFun (φ.toFun c) := by rfl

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
theorem dualDim_eq_bot_iff_coneDim_le_zero : B.dualDim = ⊥ ↔ B.coneDim ≤ 0 := by
  rw [dualDim_eq_bot_iff, coneDim_le_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ not_nonempty_iff.mp fun hn ↦ ?_⟩
  · cases n with
    | zero => rfl
    | succ k => exact absurd hn (not_nonempty_iff.mpr (h k))
  · have hle := h (n + 1) hn
    exact absurd (WithBot.coe_le_coe.mp hle) (by simp)

/-- `coneDim` equals `0` iff there is a `0`-cell and no cell of positive rank (the empty-divisor
regime). -/
theorem coneDim_eq_zero_iff :
    B.coneDim = 0 ↔ Nonempty (B.cell 0) ∧ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, hpos⟩ ↦ ?_⟩
  · by_contra h0
    have hempty : ∀ n, IsEmpty (B.cell n) := fun n ↦ match n with
      | 0 => not_nonempty_iff.mp h0
      | k + 1 => dualDim_eq_bot_iff.mp (dualDim_eq_bot_iff_coneDim_le_zero.mpr h.le) k
    exact (WithBot.bot_ne_zero : (⊥ : WithBot ℕ∞) ≠ 0)
      ((coneDim_eq_bot_iff.mpr hempty).symm.trans h)
  · exact dualDim_eq_bot_iff.mp (dualDim_eq_bot_iff_coneDim_le_zero.mpr h.le)
  · exact le_antisymm (dualDim_eq_bot_iff_coneDim_le_zero.mp (dualDim_eq_bot_iff.mpr hpos))
      (le_coneDim h0)

/-- `coneDim` is strictly positive iff `B` has a cell of positive rank. -/
theorem zero_lt_coneDim_iff : 0 < B.coneDim ↔ ∃ n, Nonempty (B.cell (n + 1)) := by
  rw [← not_iff_not, not_lt, not_exists]
  simpa only [not_nonempty_iff] using
    dualDim_eq_bot_iff_coneDim_le_zero.symm.trans dualDim_eq_bot_iff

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
      exact le_trans (WithBot.coe_le_coe.mpr (by simp : (0 : ℕ∞) ≤ 1 + n₀))
        (le_iSup_of_le n₀ (by simp [hn₀]))
    | succ k =>
      exact le_iSup_of_le k (by simp [hm, add_comm])

end BranchComplex

end TauCeti
