/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# Orthogonal sums and reindexing of hermitian spaces with an adelic frame

Let `E` be a CM field. A hermitian space with an adelic frame of signs `s` on a finite index set
`ι` (`TauCeti.FramedHermitianSpace E s`) is a pair `V = (J, x)` of a Gram matrix `J ∈ M_ι(E)` and
an adelic frame `x ∈ GL_ι(E_∞) × GL_ι(𝔸_f)` with `x* J x = diag(s)` at the infinite places and
`x* J x = 1` at the finite places. This file builds new spaces from old ones.

* The **orthogonal sum** `V ⊕ V′` of spaces of signs `s` on `ι` and `s′` on `κ` is the space of
  signs `Sum.elim s s′` on `ι ⊕ κ` with the block-diagonal Gram matrix `diag(J, J′)` and the
  block-diagonal frame `diag(x, x′)`: congruence by a block-diagonal matrix acts blockwise, and
  the concatenated sign matrix is `diag(diag(s), diag(s′))`.
* The **reindexing** of `V` along `e : ι ≃ κ` is the space of signs `s ∘ e.symm` on `κ` whose
  Gram matrix and frame are those of `V` with rows and columns reindexed along `e`.

The adelic unitary groups follow: `(g, g′) ↦ diag(g, g′)` embeds `G(s) × G(s′)` in
`G(Sum.elim s s′)` (`TauCeti.adelicUnitaryGroup.sumHom`), and reindexing identifies `G(s)` with
`G(s ∘ e.symm)` (`TauCeti.adelicUnitaryGroup.reindexEquiv`). Both constructions are compatible
with the moved spaces, the lattices and the rational points:
`V · g ⊕ V′ · g′ = (V ⊕ V′) · diag(g, g′)`, the lattice of `V ⊕ V′` is the product of the lattices,
and `diag(γ, γ′)` is a rational point of `V ⊕ V′` for rational points `γ` of `V` and `γ′` of `V′`;
reindexing carries the lattice and the rational points of `V` onto those of the reindexed space.
Two elements of `U(V ⊕ V′)` have the same right block of columns exactly when their rational
embeddings differ by `diag(x⁻¹ u x, 1)` with `u ∈ U(V)`; for `V′` a line, this identifies the
coset relation modulo `U(V)` with equality of last columns.

Orthogonal sums are how split spaces are assembled from hyperbolic planes and a core, and how the
doubled space `V ⊕ V⁻` of the doubling method is formed; reindexing reorders the coordinates of
such sums.

## Main definitions

* `TauCeti.adelicUnitaryGroup.sumHom E s s'`: the block-diagonal embedding
  `G(s) × G(s′) →* G(Sum.elim s s′)`.
* `TauCeti.adelicUnitaryGroup.reindexEquiv E e s`: the isomorphism `G(s) ≃* G(s ∘ e.symm)`.
* `TauCeti.FramedHermitianSpace.sum V V'`: the orthogonal sum `V ⊕ V′`.
* `TauCeti.FramedHermitianSpace.reindex e V`: the reindexing of `V` along `e`.

## Main results

* `TauCeti.FramedHermitianSpace.frame_sum_fst_inv_mul_fromRows`,
  `TauCeti.FramedHermitianSpace.frame_sum_snd_inv_mul_fromRows`: the coordinates of the first block
  of columns of `V ⊕ V′` in its frame.
* `TauCeti.infiniteAdelicUnitaryGroup.reindexGL_mem_iff`: reindexing an invertible matrix along
  `e` with `s ∘ e.symm = t` carries `G_∞(s)` onto `G_∞(t)`.
* `TauCeti.adelicUnitaryGroup.mem_sumElim_iff`: the components of the elements of `G(Sum.elim s s′)`
  are the unitary matrices of the block-diagonal forms.
* `TauCeti.adelicUnitaryGroup.fromBlocksGL_mem_iff`: `(diag(g_∞, g′_∞), diag(g_f, g′_f))` lies in
  `G(Sum.elim s s′)` exactly when `g ∈ G(s)` and `g′ ∈ G(s′)`, and
  `TauCeti.adelicUnitaryGroup.reindexGL_mem_iff`: the reindexing of `g` lies in `G(s ∘ e.symm)`
  exactly when `g ∈ G(s)`.
* `TauCeti.adelicUnitaryGroup.sumHom_injective`, `TauCeti.adelicUnitaryGroup.continuous_sumHom`:
  the block-diagonal embedding is injective and continuous.
* `TauCeti.FramedHermitianSpace.sum_smul`, `TauCeti.FramedHermitianSpace.reindex_smul`: sums and
  reindexing commute with moving spaces.
* `TauCeti.FramedHermitianSpace.mem_lattice_sum_iff`: `Λ_{V ⊕ V′} = Λ_V × Λ_{V′}`, and
  `TauCeti.FramedHermitianSpace.mem_lattice_reindex_iff`: the lattice of the reindexed space.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_sum`,
  `TauCeti.FramedHermitianSpace.map_sumHom_prod_rationalPoints_le`: the block-diagonal rational
  points of `V ⊕ V′`.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_eq_sumHom_iff`: the converse of
  `rationalEmbedding_sum`, and
  `TauCeti.FramedHermitianSpace.toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom`: two
  elements of `U(V ⊕ V′)` have the same right block of columns exactly when the quotient of their
  rational embeddings is `diag(x⁻¹ u x, 1)` for some `u ∈ U(V)`. For `V′` a line, this identifies
  the coset relation modulo `U(V)` with equality of last columns.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_reindex`,
  `TauCeti.FramedHermitianSpace.rationalPoints_reindex`: the rational points of the reindexed space.

## Attribution

The sum and the reindexing of spaces with an adelic frame are those of `New.Space.sum` and
`New.Space.reindex` in the file `src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code. The right-column criterion generalizes
`New.Space.IsLastColumn.inv_mul_mem_range` in
`grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of grh-lean (revision
`72fead1`) to an iff and an arbitrary second summand; its code is adapted from
TauCetiProject/TauCeti#50256 by sqrt-of-2.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

/-- **Reindexed elements of `G_∞(t)`.** Reindexing an invertible matrix along `e : ι ≃ κ` gives a
point of `G_∞(t)` exactly when the matrix lies in `G_∞(s)`, for signs with `s ∘ e.symm = t`. -/
theorem infiniteAdelicUnitaryGroup.reindexGL_mem_iff {E : Type*} [Field E] [CharZero E]
    [Algebra.IsIntegral ℚ E] [IsCMField E] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    {g : GL ι (InfiniteAdeleRing E)} :
    e.reindexGL _ g ∈ infiniteAdelicUnitaryGroup E t ↔ g ∈ infiniteAdelicUnitaryGroup E s := by
  subst h
  -- the sign matrix of `s ∘ e.symm` is the reindexed sign matrix of `s`
  have hs : (diagonal fun i ↦ (((s ∘ e.symm) i : ℤ) : InfiniteAdeleRing E)) =
      reindex e e (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    simp only [reindex_apply, submatrix_diagonal_equiv, Function.comp_def]
  rw [infiniteAdelicUnitaryGroup, infiniteAdelicUnitaryGroup, hs,
    Equiv.reindexGL_mem_unitaryGroupOf_iff]

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Block-diagonal and reindexed elements of the adelic unitary groups -/

namespace adelicUnitaryGroup

/-- The two components of an element of `G(Sum.elim s s′)` are unitary for the block-diagonal forms
`diag(s_∞, s′_∞)` and `diag(1, 1)`, and conversely. -/
theorem mem_sumElim_iff {s : ι → ℤˣ} {s' : κ → ℤˣ}
    {k : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]} :
    k ∈ adelicUnitaryGroup E (Sum.elim s s') ↔
      k.1 ∈ unitaryGroupOf (fromBlocks (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) 0 0
          (diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E))) ∧
        k.2 ∈ unitaryGroupOf (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix κ κ 𝔸ᶠ[E])) := by
  simp only [Subgroup.mem_prod, infiniteAdelicUnitaryGroup,
    diagonal_comp_sumElim (fun u : ℤˣ ↦ ((u : ℤ) : InfiniteAdeleRing E)),
    finiteAdelicUnitaryGroup, ← unitaryGroupOf_one, ← fromBlocks_one]

/-- **Block-diagonal elements of `G(Sum.elim s s′)`.** A pair of block-diagonal invertible matrices
`(diag(g_∞, g′_∞), diag(g_f, g′_f))` lies in `G(Sum.elim s s′)` exactly when `(g_∞, g_f) ∈ G(s)`
and `(g′_∞, g′_f) ∈ G(s′)`. -/
theorem fromBlocksGL_mem_iff {s : ι → ℤˣ} {s' : κ → ℤˣ}
    {g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]}
    {g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]} :
    (fromBlocksGL (g.1, g'.1), fromBlocksGL (g.2, g'.2)) ∈ adelicUnitaryGroup E (Sum.elim s s') ↔
      g ∈ adelicUnitaryGroup E s ∧ g' ∈ adelicUnitaryGroup E s' := by
  rw [mem_sumElim_iff]
  simp only [fromBlocksGL_mem_unitaryGroupOf_iff, Subgroup.mem_prod, infiniteAdelicUnitaryGroup,
    finiteAdelicUnitaryGroup, ← unitaryGroupOf_one]
  exact and_and_and_comm

variable (E) in
/-- The **block-diagonal embedding** `(g, g′) ↦ (diag(g_∞, g′_∞), diag(g_f, g′_f))` of
`G(s) × G(s′)` in the adelic unitary group `G(Sum.elim s s′)` of the concatenated signs. -/
def sumHom (s : ι → ℤˣ) (s' : κ → ℤˣ) :
    adelicUnitaryGroup E s × adelicUnitaryGroup E s' →* adelicUnitaryGroup E (Sum.elim s s') :=
  MonoidHom.codRestrict
    ((fromBlocksGL.prodMap fromBlocksGL).comp
      ((MulEquiv.prodProdProdComm (GL ι (InfiniteAdeleRing E)) (GL ι 𝔸ᶠ[E])
        (GL κ (InfiniteAdeleRing E)) (GL κ 𝔸ᶠ[E])).toMonoidHom.comp
        ((adelicUnitaryGroup E s).subtype.prodMap (adelicUnitaryGroup E s').subtype)))
    _ fun g ↦ fromBlocksGL_mem_iff.2 ⟨g.1.property, g.2.property⟩

variable {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The block-diagonal embedding is `(g, g′) ↦ (diag(g_∞, g′_∞), diag(g_f, g′_f))`. -/
@[simp]
theorem coe_sumHom (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (sumHom E s s' g : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]) =
      (fromBlocksGL ((g.1 : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1,
          (g.2 : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1),
        fromBlocksGL ((g.1 : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2,
          (g.2 : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2)) :=
  (rfl)

/-- The block-diagonal embedding `G(s) × G(s′) →* G(Sum.elim s s′)` is injective. -/
theorem sumHom_injective : Function.Injective (sumHom E s s') := by
  intro g h hgh
  rw [Subtype.ext_iff, coe_sumHom, coe_sumHom, Prod.mk.injEq] at hgh
  obtain ⟨h₁₁, h₂₁⟩ := Prod.mk.inj (fromBlocksGL_injective hgh.1)
  obtain ⟨h₁₂, h₂₂⟩ := Prod.mk.inj (fromBlocksGL_injective hgh.2)
  exact Prod.ext (Subtype.ext (Prod.ext h₁₁ h₁₂)) (Subtype.ext (Prod.ext h₂₁ h₂₂))

/-- The block-diagonal embedding `G(s) × G(s′) →* G(Sum.elim s s′)` is continuous. -/
@[fun_prop]
theorem continuous_sumHom : Continuous (sumHom E s s') := by
  have h₁ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.1 : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.2 : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_snd
  exact continuous_induced_rng.2 (((continuous_fromBlocksGL.comp (h₁.fst.prodMk h₂.fst)).prodMk
    (continuous_fromBlocksGL.comp (h₁.snd.prodMk h₂.snd))).congr fun p ↦ (coe_sumHom p).symm)

/-- **Reindexed elements of `G(s ∘ e.symm)`.** Reindexing a pair of invertible matrices along
`e : ι ≃ κ` gives an element of `G(s ∘ e.symm)` exactly when the pair lies in `G(s)`. -/
theorem reindexGL_mem_iff (e : ι ≃ κ) {g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]} :
    (e.reindexGL _ g.1, e.reindexGL _ g.2) ∈ adelicUnitaryGroup E (s ∘ e.symm) ↔
      g ∈ adelicUnitaryGroup E s := by
  rw [Subgroup.mem_prod, Subgroup.mem_prod, infiniteAdelicUnitaryGroup.reindexGL_mem_iff e rfl,
    finiteAdelicUnitaryGroup,
    ← Equiv.map_reindexGL_unitarySubgroup e, Equiv.mem_map_reindexGL_iff,
    Equiv.reindexGL_symm_apply_reindexGL]

variable (E) in
/-- The isomorphism `G(s) ≃* G(s ∘ e.symm)` reindexing both components of an adelic matrix along
`e : ι ≃ κ`; its inverse reindexes along `e.symm`. -/
def reindexEquiv (e : ι ≃ κ) (s : ι → ℤˣ) :
    adelicUnitaryGroup E s ≃* adelicUnitaryGroup E (s ∘ e.symm) :=
  MonoidHom.toMulEquiv
    ((((e.reindexGL (InfiniteAdeleRing E)).toMonoidHom.prodMap
      (e.reindexGL 𝔸ᶠ[E]).toMonoidHom).comp (adelicUnitaryGroup E s).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e).2 g.property)
    ((((e.symm.reindexGL (InfiniteAdeleRing E)).toMonoidHom.prodMap
      (e.symm.reindexGL 𝔸ᶠ[E]).toMonoidHom).comp
        (adelicUnitaryGroup E (s ∘ e.symm)).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e).1 (by simp))
    (by ext g : 3 <;> simp) (by ext g : 3 <;> simp)

/-- `reindexEquiv E e s` reindexes both components along `e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) (g : adelicUnitaryGroup E s) :
    (reindexEquiv E e s g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]) =
      (e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1,
        e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) :=
  (rfl)

/-- The inverse of `reindexEquiv E e s` reindexes both components along `e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) (g : adelicUnitaryGroup E (s ∘ e.symm)) :
    ((reindexEquiv E e s).symm g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      (e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1,
        e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2) :=
  (rfl)

/-- The reindexing isomorphism `G(s) ≃* G(s ∘ e.symm)` is continuous. -/
@[fun_prop]
theorem _root_.Equiv.continuous_adelicUnitaryGroup_reindexEquiv (e : ι ≃ κ) :
    Continuous (reindexEquiv E e s) := by
  have h : Continuous fun g : adelicUnitaryGroup E s ↦
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) := continuous_subtypeVal
  exact continuous_induced_rng.2 <|
    ((Equiv.continuous_reindexGL.comp h.fst).prodMk (Equiv.continuous_reindexGL.comp h.snd)).congr
      fun g ↦ (coe_reindexEquiv e g).symm

variable (E) in
/-- The isomorphism `G(s) ≃* G(t)` reindexing both components of an adelic matrix along
`e : ι ≃ κ`, for signs with `s ∘ e.symm = t`; its inverse reindexes along `e.symm`. -/
def reindexEquivOfEq (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t) :
    adelicUnitaryGroup E s ≃* adelicUnitaryGroup E t :=
  (reindexEquiv E e s).trans (MulEquiv.subgroupCongr (congrArg (adelicUnitaryGroup E) h))

/-- `reindexEquivOfEq E e h` reindexes both components along `e`. -/
@[simp]
theorem coe_reindexEquivOfEq (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : adelicUnitaryGroup E s) :
    (reindexEquivOfEq E e h g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]) =
      (e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1,
        e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) := by
  simp [reindexEquivOfEq, MulEquiv.subgroupCongr_apply]

/-- The inverse of `reindexEquivOfEq E e h` reindexes both components along `e.symm`. -/
@[simp]
theorem coe_reindexEquivOfEq_symm (e : ι ≃ κ) {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t)
    (g : adelicUnitaryGroup E t) :
    ((reindexEquivOfEq E e h).symm g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      (e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1,
        e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2) := by
  simp [reindexEquivOfEq, MulEquiv.subgroupCongr_symm_apply]

/-- The reindexing isomorphism `G(s) ≃* G(t)` is continuous. -/
@[fun_prop]
theorem _root_.Equiv.continuous_adelicUnitaryGroup_reindexEquivOfEq (e : ι ≃ κ)
    {s : ι → ℤˣ} {t : κ → ℤˣ} (h : s ∘ e.symm = t) :
    Continuous (reindexEquivOfEq E e h) := by
  subst h
  exact (e.continuous_adelicUnitaryGroup_reindexEquiv (E := E) (s := s)).congr fun g ↦
    Subtype.ext ((coe_reindexEquiv e g).trans (coe_reindexEquivOfEq e rfl g).symm)

end adelicUnitaryGroup

/-! ### Orthogonal sums of spaces -/

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The **orthogonal sum** `V ⊕ V′` of hermitian spaces with an adelic frame of signs `s` on `ι`
and `s′` on `κ`: the space of signs `Sum.elim s s′` on `ι ⊕ κ` with the block-diagonal Gram matrix
`diag(J, J′)` and the block-diagonal frame `diag(x, x′)`. -/
def sum (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s') :
    FramedHermitianSpace E (Sum.elim s s') where
  gram := fromBlocks V.gram 0 0 V'.gram
  frame := (fromBlocksGL (V.frame.1, V'.frame.1), fromBlocksGL (V.frame.2, V'.frame.2))
  -- congruence by `diag(x, x′)` is blockwise, and the blocks are the frame equations of `V`, `V′`
  star_mul_gram_mul_fst := by
    simp only [coe_fromBlocksGL, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      star_eq_conjTranspose, conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks]
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, V.star_mul_gram_mul_fst,
      V'.star_mul_gram_mul_fst,
      diagonal_comp_sumElim (fun u : ℤˣ ↦ ((u : ℤ) : InfiniteAdeleRing E))]
  star_mul_gram_mul_snd := by
    simp only [coe_fromBlocksGL, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      star_eq_conjTranspose, conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks]
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, V.star_mul_gram_mul_snd,
      V'.star_mul_gram_mul_snd, fromBlocks_one]

variable (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- The Gram matrix of `V ⊕ V′` is `diag(J, J′)`. -/
@[simp]
theorem gram_sum : (V.sum V').gram = fromBlocks V.gram 0 0 V'.gram :=
  (rfl)

/-- The frame of `V ⊕ V′` is `diag(x, x′)`, in both components. -/
@[simp]
theorem frame_sum :
    (V.sum V').frame =
      (fromBlocksGL (V.frame.1, V'.frame.1), fromBlocksGL (V.frame.2, V'.frame.2)) :=
  (rfl)

/-- The coordinates of the first block of columns of `V ⊕ V′` in its frame, at the infinite
places: `diag(x, x′)⁻¹ (1; 0) = (x⁻¹; 0)`. -/
theorem frame_sum_fst_inv_mul_fromRows :
    (((V.sum V').frame.1⁻¹ : GL (ι ⊕ κ) (InfiniteAdeleRing E)) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) (InfiniteAdeleRing E)) *
        (fromRows (1 : Matrix ι ι E) (0 : Matrix κ ι E)).map (algebraMap E _) =
      fromRows (((V.frame.1⁻¹ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _)) 0 := by
  simp [frame_sum, ← map_inv, coe_fromBlocksGL, fromBlocks_mul_fromRows, fromRows_map]

/-- The coordinates of the first block of columns of `V ⊕ V′` in its frame, at the finite
places: `diag(x, x′)⁻¹ (1; 0) = (x⁻¹; 0)`. -/
theorem frame_sum_snd_inv_mul_fromRows :
    (((V.sum V').frame.2⁻¹ : GL (ι ⊕ κ) (FiniteAdeleRing (𝓞 E) E)) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) (FiniteAdeleRing (𝓞 E) E)) *
        (fromRows (1 : Matrix ι ι E) (0 : Matrix κ ι E)).map (algebraMap E _) =
      fromRows (((V.frame.2⁻¹ : GL ι (FiniteAdeleRing (𝓞 E) E)) : Matrix ι ι _)) 0 := by
  simp [frame_sum, ← map_inv, coe_fromBlocksGL, fromBlocks_mul_fromRows, fromRows_map]

/-- **Moving an orthogonal sum blockwise**: `(V ⊕ V′) · diag(g, g′) = V · g ⊕ V′ · g′`. -/
theorem sum_smul (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    MulOpposite.op (adelicUnitaryGroup.sumHom E s s' (g, g')) • V.sum V' =
      (MulOpposite.op g • V).sum (MulOpposite.op g' • V') := by
  refine FramedHermitianSpace.ext rfl ?_
  simp only [frame_smul, frame_sum, MulOpposite.unop_op, adelicUnitaryGroup.coe_sumHom,
    Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, ← map_mul]

/-- **The lattice of an orthogonal sum is the product of the lattices**: `y ∈ Λ_{V ⊕ V′}` exactly
when its components on `ι` and on `κ` lie in `Λ_V` and in `Λ_{V′}`. -/
theorem mem_lattice_sum_iff {y : ι ⊕ κ → E} :
    y ∈ (V.sum V').lattice ↔ y ∘ Sum.inl ∈ V.lattice ∧ y ∘ Sum.inr ∈ V'.lattice := by
  simp only [mem_lattice_iff, frame_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Function.comp_assoc]

/-- **Block-diagonal rational points of an orthogonal sum**: if `δ ∈ U(diag(J, J′))` is the
block-diagonal matrix `diag(γ, γ′)` of `γ ∈ U(J)` and `γ′ ∈ U(J′)`, its rational embedding in
`G(Sum.elim s s′)` is the block-diagonal element of the rational embeddings of `γ` and `γ′`:
`diag(x, x′)⁻¹ diag(γ, γ′) diag(x, x′) = diag(x⁻¹ γ x, x′⁻¹ γ′ x′)`. -/
theorem rationalEmbedding_sum {δ : unitaryGroupOf (V.sum V').gram} {γ : unitaryGroupOf V.gram}
    {γ' : unitaryGroupOf V'.gram} (hδ : (δ : GL (ι ⊕ κ) E) = fromBlocksGL ((γ : GL ι E), γ')) :
    (V.sum V').rationalEmbedding δ =
      adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding γ, V'.rationalEmbedding γ') := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
  simp only [coe_rationalEmbedding, frame_sum, hδ, RingHom.map_fromBlocksGL,
    adelicUnitaryGroup.coe_sumHom, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The block-diagonal elements `diag(γ, γ′)` with `γ ∈ Γ_V` and `γ′ ∈ Γ_{V′}` are rational points
of `V ⊕ V′`. -/
theorem map_sumHom_prod_rationalPoints_le :
    (V.rationalPoints.prod V'.rationalPoints).map (adelicUnitaryGroup.sumHom E s s') ≤
      (V.sum V').rationalPoints := by
  rw [rationalPoints_def, rationalPoints_def, rationalPoints_def]
  rintro _ ⟨⟨_, _⟩, ⟨⟨γ, rfl⟩, ⟨γ', rfl⟩⟩, rfl⟩
  have hδ : fromBlocksGL ((γ : GL ι E), (γ' : GL κ E)) ∈ unitaryGroupOf (V.sum V').gram := by
    rw [gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨γ.property, γ'.property⟩
  exact ⟨⟨_, hδ⟩, rationalEmbedding_sum V V' rfl⟩

/-- An element `k ∈ U(V ⊕ V′)` has rational embedding `diag(x⁻¹ u x, x′⁻¹ u′ x′)` exactly when it
is the block-diagonal matrix `diag(u, u′)` of `u ∈ U(V)` and `u′ ∈ U(V′)`: the converse of
`rationalEmbedding_sum`. -/
theorem rationalEmbedding_eq_sumHom_iff (k : unitaryGroupOf (V.sum V').gram)
    (u : unitaryGroupOf V.gram) (u' : unitaryGroupOf V'.gram) :
    (V.sum V').rationalEmbedding k =
        adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding u, V'.rationalEmbedding u') ↔
      (k : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), u') := by
  refine ⟨fun h ↦ ?_, rationalEmbedding_sum V V'⟩
  let k' : unitaryGroupOf (V.sum V').gram := ⟨fromBlocksGL ((u : GL ι E), u'), by
    rw [gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨u.property, u'.property⟩⟩
  -- The underlying matrix of `k'` is `diag(u, u′)` by its definition.
  have hk' : (k' : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), u') := rfl
  rw [← hk', (V.sum V').rationalEmbedding_injective (h.trans (rationalEmbedding_sum V V' hk').symm)]

/-- **Right columns index the cosets of `U(V)`**: elements `γ, δ ∈ U(V ⊕ V′)` have the same right
block of columns exactly when `diag(x, x′)⁻¹ γ⁻¹ δ diag(x, x′) = diag(x⁻¹ u x, 1)` for some
`u ∈ U(V)`. -/
theorem toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom
    (γ δ : unitaryGroupOf (V.sum V').gram) :
    ((γ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ =
        ((δ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ ↔
      ∃ u : unitaryGroupOf V.gram,
        ((V.sum V').rationalEmbedding γ)⁻¹ * (V.sum V').rationalEmbedding δ =
          adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding u, 1) := by
  -- View elements of `U(V ⊕ V′)` in `U(diag(J_V, J_{V′}))`; only the membership proof changes.
  let j (k : unitaryGroupOf (V.sum V').gram) :
      unitaryGroupOf (fromBlocks V.gram 0 0 V'.gram) :=
    ⟨k, by simpa only [gram_sum] using k.property⟩
  rw [unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl
      V'.isUnit_gram.isRegular.left (j γ) (j δ), MonoidHom.mem_range]
  refine exists_congr fun u ↦ ?_
  rw [← map_inv, ← map_mul, ← map_one V'.rationalEmbedding, rationalEmbedding_eq_sumHom_iff,
    Subtype.ext_iff,
    unitaryGroupOf.coe_fromBlocksInl, eq_comm]
  -- The underlying matrices of `j γ` and `j δ` are those of `γ` and `δ` by definition of `j`.
  rfl

/-! ### Reindexing spaces -/

/-- The **reindexing** of a hermitian space with an adelic frame along `e : ι ≃ κ`: the space of
signs `s ∘ e.symm` on `κ` whose Gram matrix and frame are those of `V` with rows and columns
reindexed along `e`. -/
def reindex (e : ι ≃ κ) (V : FramedHermitianSpace E s) : FramedHermitianSpace E (s ∘ e.symm) where
  gram := Matrix.reindex e e V.gram
  frame := (e.reindexGL _ V.frame.1, e.reindexGL _ V.frame.2)
  -- congruence commutes with reindexing, and the reindexed frame equations are those of `V`
  star_mul_gram_mul_fst := by
    rw [← reindex_map, Equiv.star_reindexGL_mul_reindex_mul_reindexGL, V.star_mul_gram_mul_fst,
      reindex_apply, submatrix_diagonal_equiv]
    simp only [Function.comp_def]
  star_mul_gram_mul_snd := by
    rw [← reindex_map, Equiv.star_reindexGL_mul_reindex_mul_reindexGL, V.star_mul_gram_mul_snd,
      reindex_apply, submatrix_one_equiv]

variable (e : ι ≃ κ)

/-- The Gram matrix of the reindexed space is the reindexed Gram matrix. -/
@[simp]
theorem gram_reindex : (V.reindex e).gram = Matrix.reindex e e V.gram :=
  (rfl)

/-- The frame of the reindexed space is the reindexed frame, in both components. -/
@[simp]
theorem frame_reindex : (V.reindex e).frame = (e.reindexGL _ V.frame.1, e.reindexGL _ V.frame.2) :=
  (rfl)

/-- **Reindexing commutes with moving spaces**: the reindexing of `V · g` is the reindexing of `V`
moved by the reindexing of `g`. -/
theorem reindex_smul (g : adelicUnitaryGroup E s) :
    MulOpposite.op (adelicUnitaryGroup.reindexEquiv E e s g) • V.reindex e =
      (MulOpposite.op g • V).reindex e := by
  refine FramedHermitianSpace.ext rfl ?_
  simp only [frame_smul, frame_reindex, MulOpposite.unop_op, adelicUnitaryGroup.coe_reindexEquiv,
    Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, map_mul]

/-- **The lattice of a reindexed space**: `y ∈ Λ_{V.reindex e}` exactly when `y ∘ e ∈ Λ_V`. -/
theorem mem_lattice_reindex_iff {y : κ → E} : y ∈ (V.reindex e).lattice ↔ y ∘ e ∈ V.lattice := by
  simp only [mem_lattice_iff, frame_reindex, ← map_inv, Equiv.coe_reindexGL,
    submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, Function.comp_assoc]
  exact ⟨fun h i ↦ by simpa using h (e i), fun h i ↦ h _⟩

/-- **Rational points of a reindexed space**: if `δ ∈ U(reindex e e J)` is the reindexing of
`γ ∈ U(J)`, its rational embedding is the reindexing of the rational embedding of `γ`. -/
theorem rationalEmbedding_reindex {δ : unitaryGroupOf (V.reindex e).gram}
    {γ : unitaryGroupOf V.gram} (hδ : (δ : GL κ E) = e.reindexGL E γ) :
    (V.reindex e).rationalEmbedding δ =
      adelicUnitaryGroup.reindexEquiv E e s (V.rationalEmbedding γ) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;>
  simp [coe_rationalEmbedding, frame_reindex, hδ, Equiv.coe_reindexGL,
    adelicUnitaryGroup.coe_reindexEquiv, submatrix_map]

/-- **The rational points of a reindexed space** are the reindexed rational points:
`Γ_{V.reindex e}` is the image of `Γ_V` under the reindexing `G(s) ≃* G(s ∘ e.symm)`. -/
theorem rationalPoints_reindex :
    (V.reindex e).rationalPoints =
      V.rationalPoints.map (adelicUnitaryGroup.reindexEquiv E e s).toMonoidHom := by
  rw [rationalPoints_def, rationalPoints_def]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨δ, rfl⟩
    -- `δ` is the reindexing of `γ = (e.symm).reindexGL δ ∈ U(J)`
    have hγ : e.symm.reindexGL E δ ∈ unitaryGroupOf V.gram := by
      rw [← Equiv.reindexGL_mem_unitaryGroupOf_iff (e := e), Equiv.reindexGL_apply_symm_reindexGL,
        ← gram_reindex]
      exact δ.property
    exact ⟨V.rationalEmbedding ⟨_, hγ⟩, ⟨_, rfl⟩,
      (V.rationalEmbedding_reindex e (Equiv.reindexGL_apply_symm_reindexGL e E δ).symm).symm⟩
  · rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    have hδ : e.reindexGL E γ ∈ unitaryGroupOf (V.reindex e).gram := by
      rw [gram_reindex, Equiv.reindexGL_mem_unitaryGroupOf_iff]
      exact γ.property
    exact ⟨⟨_, hδ⟩, V.rationalEmbedding_reindex e rfl⟩

end FramedHermitianSpace

end TauCeti
