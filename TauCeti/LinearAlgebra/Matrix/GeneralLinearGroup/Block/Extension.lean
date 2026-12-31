/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Groups of block triangular matrices with prescribed blocks

Let `G₁` and `G₂` be subgroups of `GL n R` and `GL m R`, and let `M` be an additive group of
`n × m` matrices which is stable under left multiplication by `G₁` and right multiplication by
`G₂`. The matrices `(g₁ u; 0 g₂)` with `g₁ ∈ G₁`, `g₂ ∈ G₂` and `u ∈ M` form a subgroup
`blockExtensionGroup G₁ G₂ M` of `GL (n ⊕ m) R`, a split extension of `G₁ × G₂` by `M`.

## Main definitions

* `TauCeti.blockExtensionGroup G₁ G₂ M`: the group of the matrices `(g₁ u; 0 g₂)`.
* `TauCeti.blockExtensionGroup.diagonalHom`: the inclusion `(g₁, g₂) ↦ (g₁ 0; 0 g₂)`.
* `TauCeti.blockExtensionGroup.unipotentHom`: the inclusion `u ↦ (1 u; 0 1)`.
* `TauCeti.blockExtensionGroup.diag`: the projection `(g₁ u; 0 g₂) ↦ (g₁, g₂)`.
* `TauCeti.blockExtensionGroup.toGroupExtension`: the extension formed by `unipotentHom` and
  `diag`, and `TauCeti.blockExtensionGroup.splitting`, its splitting by `diagonalHom`.

## Main results

* `TauCeti.blockExtensionGroup.mem_iff`: membership in terms of the blocks.
* `TauCeti.blockExtensionGroup.diag_eq_of_coe_eq`: `diag` reads off the diagonal blocks.
* `TauCeti.blockExtensionGroup.unipotentHom_eq_conj`: `(g₁, g₂)` acts on `M` by `u ↦ g₁ u g₂⁻¹`.
-/

public section

noncomputable section

open Matrix Multiplicative

namespace TauCeti

variable {R n m : Type*} [Ring R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The group of block triangular matrices `(g₁ u; 0 g₂)` with `g₁ ∈ G₁`, `g₂ ∈ G₂` and `u ∈ M`,
for subgroups `G₁` of `GL n R` and `G₂` of `GL m R` and an additive group `M` of `n × m` matrices
stable under left multiplication by `G₁` and right multiplication by `G₂`. -/
def blockExtensionGroup (G₁ : Subgroup (GL n R)) (G₂ : Subgroup (GL m R))
    (M : AddSubgroup (Matrix n m R)) (hG₁ : ∀ g ∈ G₁, ∀ u ∈ M, (g : Matrix n n R) * u ∈ M)
    (hG₂ : ∀ g ∈ G₂, ∀ u ∈ M, u * (g : Matrix m m R) ∈ M) : Subgroup (GL (n ⊕ m) R) where
  carrier := {A | ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, ∃ u ∈ M,
    (A : Matrix (n ⊕ m) (n ⊕ m) R) = fromBlocks (g₁ : Matrix n n R) u 0 (g₂ : Matrix m m R)}
  mul_mem' := by
    rintro A B ⟨g₁, hg₁, g₂, hg₂, u, hu, hA⟩ ⟨h₁, hh₁, h₂, hh₂, v, hv, hB⟩
    exact ⟨g₁ * h₁, mul_mem hg₁ hh₁, g₂ * h₂, mul_mem hg₂ hh₂, _,
      add_mem (hG₁ _ hg₁ _ hv) (hG₂ _ hh₂ _ hu), by simp [hA, hB, fromBlocks_multiply]⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, 0, zero_mem _, by simp⟩
  inv_mem' := by
    rintro A ⟨g₁, hg₁, g₂, hg₂, u, hu, hA⟩
    refine ⟨g₁⁻¹, inv_mem hg₁, g₂⁻¹, inv_mem hg₂, _,
      neg_mem (hG₂ _ (inv_mem hg₂) _ (hG₁ _ (inv_mem hg₁) _ hu)), ?_⟩
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hA, fromBlocks_multiply, ← fromBlocks_one]
    simp [← Matrix.mul_assoc]

namespace blockExtensionGroup

section

variable {G₁ : Subgroup (GL n R)} {G₂ : Subgroup (GL m R)} {M : AddSubgroup (Matrix n m R)}
  {hG₁ : ∀ g ∈ G₁, ∀ u ∈ M, (g : Matrix n n R) * u ∈ M}
  {hG₂ : ∀ g ∈ G₂, ∀ u ∈ M, u * (g : Matrix m m R) ∈ M}

/-- A matrix lies in `blockExtensionGroup G₁ G₂ M` exactly when it is `(g₁ u; 0 g₂)` with
`g₁ ∈ G₁`, `g₂ ∈ G₂` and `u ∈ M`. -/
@[simp]
theorem mem_iff {A : GL (n ⊕ m) R} :
    A ∈ blockExtensionGroup G₁ G₂ M hG₁ hG₂ ↔ ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, ∃ u ∈ M,
      (A : Matrix (n ⊕ m) (n ⊕ m) R) = fromBlocks (g₁ : Matrix n n R) u 0 (g₂ : Matrix m m R) :=
  Iff.rfl

end

variable (G₁ : Subgroup (GL n R)) (G₂ : Subgroup (GL m R)) (M : AddSubgroup (Matrix n m R))
  (hG₁ : ∀ g ∈ G₁, ∀ u ∈ M, (g : Matrix n n R) * u ∈ M)
  (hG₂ : ∀ g ∈ G₂, ∀ u ∈ M, u * (g : Matrix m m R) ∈ M)

/-- The inclusion `(g₁, g₂) ↦ (g₁ 0; 0 g₂)` of the block diagonal matrices. -/
def diagonalHom : G₁ × G₂ →* blockExtensionGroup G₁ G₂ M hG₁ hG₂ :=
  (fromBlocksGL.comp (G₁.subtype.prodMap G₂.subtype)).codRestrict _ fun g ↦
    ⟨g.1, g.1.property, g.2, g.2.property, 0, zero_mem _, by simp⟩

/-- The matrix underlying `diagonalHom (g₁, g₂)` is the block diagonal matrix `(g₁ 0; 0 g₂)`. -/
@[simp]
theorem coe_diagonalHom (g : G₁ × G₂) :
    (diagonalHom G₁ G₂ M hG₁ hG₂ g : GL (n ⊕ m) R) =
      fromBlocksGL ((g.1 : GL n R), (g.2 : GL m R)) :=
  (rfl)

/-- The inclusion `u ↦ (1 u; 0 1)` of the block unipotent matrices. -/
def unipotentHom : Multiplicative M →* blockExtensionGroup G₁ G₂ M hG₁ hG₂ :=
  (upperBlockGLHom.comp M.subtype.toMultiplicative).codRestrict _ fun u ↦
    ⟨1, one_mem _, 1, one_mem _, u.toAdd, u.toAdd.property, by simp⟩

/-- The matrix underlying `unipotentHom u` is the block unipotent matrix `(1 u; 0 1)`. -/
@[simp]
theorem coe_unipotentHom (u : Multiplicative M) :
    (unipotentHom G₁ G₂ M hG₁ hG₂ u : GL (n ⊕ m) R) =
      upperBlockGL (u.toAdd : Matrix n m R) :=
  upperBlockGLHom_apply _

variable {G₁ G₂ M hG₁ hG₂} in
/-- Conjugation by the block diagonal matrix `(g₁ 0; 0 g₂)` sends the block unipotent matrix of `u`
to that of `g₁ u g₂⁻¹`. -/
theorem unipotentHom_eq_conj {g : G₁ × G₂} {u v : M}
    (h : (v : Matrix n m R) =
      ((g.1 : GL n R) : Matrix n n R) * (u : Matrix n m R) *
        (((g.2 : GL m R)⁻¹ : GL m R) : Matrix m m R)) :
    unipotentHom G₁ G₂ M hG₁ hG₂ (ofAdd v) = diagonalHom G₁ G₂ M hG₁ hG₂ g *
      unipotentHom G₁ G₂ M hG₁ hG₂ (ofAdd u) * (diagonalHom G₁ G₂ M hG₁ hG₂ g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact Subtype.ext (Units.ext (by simp [fromBlocks_multiply, h, Matrix.mul_assoc]))

variable {G₁ G₂ M hG₁ hG₂} in
/-- An element of `blockExtensionGroup G₁ G₂ M` in block form. -/
private theorem exists_eq_fromBlocks (A : blockExtensionGroup G₁ G₂ M hG₁ hG₂) :
    ∃ g : G₁ × G₂, ∃ u ∈ M, ((A : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R) =
      fromBlocks ((g.1 : GL n R) : Matrix n n R) u 0 ((g.2 : GL m R) : Matrix m m R) :=
  let ⟨g₁, hg₁, g₂, hg₂, u, hu, h⟩ := A.property
  ⟨(⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩), u, hu, h⟩

/-- The blocks of a matrix `(g₁ u; 0 g₂)` determine the pair `(g₁, g₂)`. -/
private theorem ext_of_fromBlocks {g h : G₁ × G₂} {u v : Matrix n m R}
    (H : fromBlocks ((g.1 : GL n R) : Matrix n n R) u 0 ((g.2 : GL m R) : Matrix m m R) =
      fromBlocks ((h.1 : GL n R) : Matrix n n R) v 0 ((h.2 : GL m R) : Matrix m m R)) : g = h :=
  Prod.ext (Subtype.ext (Units.ext (fromBlocks_inj.1 H).1))
    (Subtype.ext (Units.ext (fromBlocks_inj.1 H).2.2.2))

/-- The projection `(g₁ u; 0 g₂) ↦ (g₁, g₂)` to the diagonal blocks. -/
def diag : blockExtensionGroup G₁ G₂ M hG₁ hG₂ →* G₁ × G₂ where
  toFun A := (exists_eq_fromBlocks A).choose
  map_one' := by
    obtain ⟨u, -, h⟩ := (exists_eq_fromBlocks (1 : blockExtensionGroup G₁ G₂ M hG₁ hG₂)).choose_spec
    exact ext_of_fromBlocks G₁ G₂ (u := u) (v := 0) (h.symm.trans (by simp))
  map_mul' A B := by
    obtain ⟨u, -, hA⟩ := (exists_eq_fromBlocks A).choose_spec
    obtain ⟨v, -, hB⟩ := (exists_eq_fromBlocks B).choose_spec
    obtain ⟨w, -, hAB⟩ := (exists_eq_fromBlocks (A * B)).choose_spec
    set g := (exists_eq_fromBlocks A).choose
    set h := (exists_eq_fromBlocks B).choose
    exact ext_of_fromBlocks G₁ G₂ (u := w)
      (v := ((g.1 : GL n R) : Matrix n n R) * v + u * ((h.2 : GL m R) : Matrix m m R))
      (hAB.symm.trans (by simp [hA, hB, fromBlocks_multiply]))

variable {G₁ G₂ M hG₁ hG₂} in
/-- The projection takes `(g₁ u; 0 g₂)` to `(g₁, g₂)`. -/
theorem diag_eq_of_coe_eq {A : blockExtensionGroup G₁ G₂ M hG₁ hG₂} {g : G₁ × G₂}
    {u : Matrix n m R} (h : ((A : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R) =
      fromBlocks ((g.1 : GL n R) : Matrix n n R) u 0 ((g.2 : GL m R) : Matrix m m R)) :
    diag G₁ G₂ M hG₁ hG₂ A = g :=
  ext_of_fromBlocks G₁ G₂ ((exists_eq_fromBlocks A).choose_spec.choose_spec.2.symm.trans h)

/-- The projection to the diagonal blocks is a retraction of the inclusion of the block diagonal
matrices. -/
@[simp]
theorem diag_diagonalHom (g : G₁ × G₂) :
    diag G₁ G₂ M hG₁ hG₂ (diagonalHom G₁ G₂ M hG₁ hG₂ g) = g :=
  diag_eq_of_coe_eq (u := 0) (by simp)

/-- The projection to the diagonal blocks is trivial on the block unipotent matrices. -/
@[simp]
theorem diag_unipotentHom (u : Multiplicative M) :
    diag G₁ G₂ M hG₁ hG₂ (unipotentHom G₁ G₂ M hG₁ hG₂ u) = 1 :=
  diag_eq_of_coe_eq (u := u.toAdd) (by simp)

/-- The first component of `diag A` is the upper left block of `A`. -/
@[simp]
theorem coe_diag_fst (A : blockExtensionGroup G₁ G₂ M hG₁ hG₂) :
    (((diag G₁ G₂ M hG₁ hG₂ A).1 : GL n R) : Matrix n n R) =
      ((A : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ := by
  obtain ⟨g, u, -, h⟩ := exists_eq_fromBlocks A
  rw [diag_eq_of_coe_eq h, h, toBlocks_fromBlocks₁₁]

/-- The second component of `diag A` is the lower right block of `A`. -/
@[simp]
theorem coe_diag_snd (A : blockExtensionGroup G₁ G₂ M hG₁ hG₂) :
    (((diag G₁ G₂ M hG₁ hG₂ A).2 : GL m R) : Matrix m m R) =
      ((A : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₂₂ := by
  obtain ⟨g, u, -, h⟩ := exists_eq_fromBlocks A
  rw [diag_eq_of_coe_eq h, h, toBlocks_fromBlocks₂₂]

/-- The group of block triangular matrices `(g₁ u; 0 g₂)` as an extension of `G₁ × G₂` by the
additive group `M`. -/
def toGroupExtension :
    GroupExtension (Multiplicative M) (blockExtensionGroup G₁ G₂ M hG₁ hG₂) (G₁ × G₂) where
  inl := unipotentHom G₁ G₂ M hG₁ hG₂
  rightHom := diag G₁ G₂ M hG₁ hG₂
  inl_injective u v h := by
    have h := congr((($h : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R))
    simpa [fromBlocks_inj] using h
  range_inl_eq_ker_rightHom := by
    ext A
    refine ⟨?_, fun hA ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      exact diag_unipotentHom G₁ G₂ M hG₁ hG₂ u
    · obtain ⟨g, u, hu, h⟩ := exists_eq_fromBlocks A
      obtain rfl : g = 1 := (diag_eq_of_coe_eq h).symm.trans hA
      exact ⟨ofAdd ⟨u, hu⟩, Subtype.ext (Units.ext (by simp [h]))⟩
  rightHom_surjective g := ⟨_, diag_diagonalHom G₁ G₂ M hG₁ hG₂ g⟩

/-- The inclusion of the kernel of the extension `toGroupExtension` is `unipotentHom`. -/
@[simp]
theorem toGroupExtension_inl :
    (toGroupExtension G₁ G₂ M hG₁ hG₂).inl = unipotentHom G₁ G₂ M hG₁ hG₂ :=
  (rfl)

/-- The projection of the extension `toGroupExtension` is `diag`. -/
@[simp]
theorem toGroupExtension_rightHom :
    (toGroupExtension G₁ G₂ M hG₁ hG₂).rightHom = diag G₁ G₂ M hG₁ hG₂ :=
  (rfl)

/-- The block diagonal matrices split the extension `toGroupExtension`. -/
def splitting : (toGroupExtension G₁ G₂ M hG₁ hG₂).Splitting where
  __ := diagonalHom G₁ G₂ M hG₁ hG₂
  rightInverse_rightHom := diag_diagonalHom G₁ G₂ M hG₁ hG₂

/-- The homomorphism underlying the splitting of `toGroupExtension` is `diagonalHom`. -/
@[simp]
theorem splitting_toMonoidHom :
    (splitting G₁ G₂ M hG₁ hG₂).toMonoidHom = diagonalHom G₁ G₂ M hG₁ hG₂ :=
  (rfl)

/-- The splitting sends `(g₁, g₂)` to the block diagonal matrix `(g₁ 0; 0 g₂)`. -/
@[simp]
theorem splitting_apply (g : G₁ × G₂) :
    splitting G₁ G₂ M hG₁ hG₂ g = diagonalHom G₁ G₂ M hG₁ hG₂ g :=
  (rfl)

end blockExtensionGroup

end TauCeti
