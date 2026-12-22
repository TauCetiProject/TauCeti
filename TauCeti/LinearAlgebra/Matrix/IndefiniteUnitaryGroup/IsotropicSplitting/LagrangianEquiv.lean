/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Lagrangians under isometries and through an isotropic frame

Let `A` be a matrix on `n` and `D` a splitting of `A` over a core `A₀`
(`TauCeti.IsotropicSplitting`), with isotropic frames `k`, `l` and core embedding `ι`.

An element `g` of the unitary group of `A` moves `D` to the splitting `g • D` with frames `g k`,
`g l` and `g ι`; its coordinates are those of `D` composed with `g⁻¹`, and for a complete
splitting `P` the Lagrangian of `g • P` is `g • P.lagrangian`. Isometries carry Lagrangians of `A`
to Lagrangians of `A`.

The Lagrangians of `A` containing the span of `k` correspond to the Lagrangians of the core: `L₀`
goes to the span of `k` and `ι L₀`, and `L` goes back to its preimage under `ι`.

## Main definitions

* an `SMul` instance: the unitary group of `A` moves splittings of `A`.
* `TauCeti.IsotropicSplitting.lagrangianEquiv`: Lagrangians of the core correspond to Lagrangians
  of `A` containing the span of `k`.

## Main results

* `Matrix.IsLagrangian.smul`: the image of a Lagrangian under an isometry is a Lagrangian.
* `Matrix.CompleteSplitting.lagrangian_smul`: the Lagrangian of `g • P` is `g • P.lagrangian`.
* `TauCeti.IsotropicSplitting.isLagrangian_comap` and
  `TauCeti.IsotropicSplitting.isLagrangian_sup_map`: the two directions of the correspondence.
* `TauCeti.IsotropicSplitting.lagrangian_comp`: the Lagrangian of the composite of `D` with a
  complete splitting of the core.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.isometrySplitting`, `New.SiegelWeil.mem_comap_iff_forall_dot_eq_zero` and
`New.SiegelWeil.exists_lagrangian_equiv_containing`, as found in
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (`src/Lib/SiegelWeil/Formula/`). There
Lagrangians and splittings are bundled over a hermitian space; here they are stated for a matrix
`A` and any core `A₀`.
-/

public section

noncomputable section

open Matrix Pointwise

variable {R : Type*} [CommRing R] [StarRing R] {n n₀ p q : Type*} [Fintype n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}

namespace Matrix

variable [DecidableEq n] {L : Submodule R (n → R)}

/-- **Isometries carry Lagrangians to Lagrangians**: for `g` in the unitary group of `A`, the image
`g • L` of a Lagrangian `L` of `A` is a Lagrangian of `A`. -/
theorem IsLagrangian.smul (hL : A.IsLagrangian L) (g : unitaryGroupOf A) :
    A.IsLagrangian (g • L) := by
  have hg := mem_unitaryGroupOf_iff_forall_dotProduct.1 g.property
  have mem (y : n → R) : y ∈ g • L ↔ g⁻¹ • y ∈ L :=
    ⟨fun h ↦ by
      obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h
      simpa using hx,
     fun h ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, h, smul_inv_smul g y⟩⟩
  have pair (x y : n → R) : star (g • x) ⬝ᵥ A *ᵥ y = star x ⬝ᵥ A *ᵥ (g⁻¹ • y) := by
    conv_lhs => rw [← smul_inv_smul g y]
    exact hg x _
  refine isLagrangian_iff.2 fun y ↦ ?_
  rw [mem, hL.mem_iff]
  constructor
  · intro h x' hx'
    rw [← smul_inv_smul g x', pair]
    exact h _ ((mem x').1 hx')
  · intro h x hx
    rw [← pair]
    exact h _ ((mem _).2 (by simpa using hx))

end Matrix

namespace TauCeti.IsotropicSplitting

/-! ### Isometries move splittings -/

section Smul

variable [DecidableEq n]

/-- An element `g` of the unitary group of `A` moves a splitting of `A`: the frames of `g • D` are
`g k`, `g l` and `g ι`. -/
instance : SMul (unitaryGroupOf A) (IsotropicSplitting A A₀ p) where
  smul g D :=
    have hg : star ((g : GL n R) : Matrix n n R) * A * ((g : GL n R) : Matrix n n R) = A :=
      mem_unitaryGroupOf_iff.1 g.property
    { k := ((g : GL n R) : Matrix n n R) * D.k
      l := ((g : GL n R) : Matrix n n R) * D.l
      ι := ((g : GL n R) : Matrix n n R) * D.ι
      isHermitian := D.isHermitian
      isUnit_core := D.isUnit_core
      gram_kk := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.k D.k, D.gram_kk]
      gram_ll := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.l, D.gram_ll]
      gram_lk := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.k, D.gram_lk]
      gram_ιι := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.ι D.ι, D.gram_ιι]
      gram_ιk := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.ι D.k, D.gram_ιk]
      gram_ιl := by rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.ι D.l, D.gram_ιl]
      card_eq := D.card_eq }

variable (D : IsotropicSplitting A A₀ p) (g : unitaryGroupOf A)

@[simp] theorem smul_k : (g • D).k = ((g : GL n R) : Matrix n n R) * D.k := (rfl)

@[simp] theorem smul_l : (g • D).l = ((g : GL n R) : Matrix n n R) * D.l := (rfl)

@[simp] theorem smul_ι : (g • D).ι = ((g : GL n R) : Matrix n n R) * D.ι := (rfl)

private theorem star_mul_eq (g : unitaryGroupOf A) :
    star ((g : GL n R) : Matrix n n R) * A =
      A * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [InvMemClass.coe_inv, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property]

/-- The coordinate along `k` of the moved splitting is `kCoord g⁻¹`. -/
@[simp]
theorem smul_kCoord :
    (g • D).kCoord = D.kCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [kCoord_def, kCoord_def, smul_l, conjTranspose_mul, Matrix.mul_assoc, ← star_eq_conjTranspose,
    star_mul_eq, Matrix.mul_assoc]

/-- The coordinate along `l` of the moved splitting is `lCoord g⁻¹`. -/
@[simp]
theorem smul_lCoord :
    (g • D).lCoord = D.lCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [lCoord_def, lCoord_def, smul_k, conjTranspose_mul, Matrix.mul_assoc, ← star_eq_conjTranspose,
    star_mul_eq, Matrix.mul_assoc]

/-- The coordinate along the core of the moved splitting is `ιCoord g⁻¹`. -/
@[simp]
theorem smul_ιCoord :
    (g • D).ιCoord = D.ιCoord * (((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) := by
  rw [ιCoord_def, ιCoord_def, smul_ι, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← star_eq_conjTranspose, star_mul_eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The Lagrangian of the moved complete splitting `g • P` is the image under `g` of the Lagrangian
of `P`. -/
@[simp]
theorem _root_.Matrix.CompleteSplitting.lagrangian_smul (P : CompleteSplitting A p) :
    CompleteSplitting.lagrangian (g • P) = g • P.lagrangian := by
  rw [CompleteSplitting.lagrangian_def, CompleteSplitting.lagrangian_def, smul_k,
    Subgroup.smul_def, GeneralLinearGroup.smul_range_mulVecLin]

end Smul

/-! ### Lagrangians through the frame `k` -/

variable {D : IsotropicSplitting A A₀ p}

private theorem form_ι_ι (x y : n₀ → R) :
    star (D.ι *ᵥ x) ⬝ᵥ A *ᵥ D.ι *ᵥ y = star x ⬝ᵥ A₀ *ᵥ y := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_ιι]

private theorem form_k_ι (a : p → R) (y : n₀ → R) : star (D.k *ᵥ a) ⬝ᵥ A *ᵥ D.ι *ᵥ y = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_kι, zero_mulVec, dotProduct_zero]

private theorem form_ι_k (x : n₀ → R) (b : p → R) : star (D.ι *ᵥ x) ⬝ᵥ A *ᵥ D.k *ᵥ b = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_ιk, zero_mulVec, dotProduct_zero]

private theorem form_k_k (a b : p → R) : star (D.k *ᵥ a) ⬝ᵥ A *ᵥ D.k *ᵥ b = 0 := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, D.gram_kk, zero_mulVec, dotProduct_zero]

/-- A vector orthogonal to the span of `k` is `k a + ι w`, with `a = kCoord y`, `w = ιCoord y`. -/
private theorem eq_k_mulVec_add_ι_mulVec {y : n → R}
    (hy : ∀ a, star (D.k *ᵥ a) ⬝ᵥ A *ᵥ y = 0) :
    D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y) = y := by
  have hz (a : p → R) : star a ⬝ᵥ D.lCoord *ᵥ y = 0 := by
    rw [lCoord_def, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact hy a
  have hl : D.lCoord *ᵥ y = 0 := funext fun j ↦ by
    simpa [Pi.star_single] using hz (Pi.single j 1)
  simpa [hl] using D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec y

variable {L : Submodule R (n → R)} {L₀ : Submodule R (n₀ → R)}

/-- **The trace of a Lagrangian on the core.** If a Lagrangian `L` of `A` contains the span of
`k`, its preimage under `ι` is a Lagrangian of the core `A₀`. -/
theorem isLagrangian_comap (hL : A.IsLagrangian L) (hk : LinearMap.range D.k.mulVecLin ≤ L) :
    A₀.IsLagrangian (L.comap D.ι.mulVecLin) := by
  refine isLagrangian_iff.2 fun y ↦ ⟨fun hy x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← form_ι_ι (D := D)]
    exact hL.dotProduct_eq_zero hx hy
  -- A vector `v` of `L` is `k a + ι w` with `ι w` in `L`.
  rw [Submodule.mem_comap, mulVecLin_apply]
  refine hL.mem_iff.2 fun v hv ↦ ?_
  have hv' := eq_k_mulVec_add_ι_mulVec (D := D) fun a ↦ hL.dotProduct_eq_zero (hk ⟨a, rfl⟩) hv
  have hw : D.ι *ᵥ (D.ιCoord *ᵥ v) ∈ L := by
    rw [← add_mem_cancel_left (hk ⟨D.kCoord *ᵥ v, rfl⟩), mulVecLin_apply, hv']
    exact hv
  rw [← hv', star_add, add_dotProduct, form_k_ι, zero_add, form_ι_ι]
  exact h _ hw

/-- **The Lagrangian through `k` of a Lagrangian of the core.** For a Lagrangian `L₀` of the core
`A₀`, the span of `k` and `ι L₀` is a Lagrangian of `A`. -/
theorem isLagrangian_sup_map (hL₀ : A₀.IsLagrangian L₀) :
    A.IsLagrangian (LinearMap.range D.k.mulVecLin ⊔ L₀.map D.ι.mulVecLin) := by
  have mem (y : n → R) : y ∈ LinearMap.range D.k.mulVecLin ⊔ L₀.map D.ι.mulVecLin ↔
      ∃ a, ∃ w ∈ L₀, D.k *ᵥ a + D.ι *ᵥ w = y := by
    simp [Submodule.mem_sup]
  refine isLagrangian_iff.2 fun y ↦ ⟨fun hy x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, w, hw, rfl⟩ := (mem y).1 hy
    obtain ⟨a', w', hw', rfl⟩ := (mem x).1 hx
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, form_k_k, form_k_ι, form_ι_k,
      form_ι_ι, hL₀.dotProduct_eq_zero hw' hw, add_zero]
  -- `y` is orthogonal to `k`, so `y = k a + ι w`, and `w` is orthogonal to `L₀`.
  have hy := eq_k_mulVec_add_ι_mulVec (D := D) fun a ↦
    h (D.k *ᵥ a) ((mem _).2 ⟨a, 0, zero_mem _, by simp⟩)
  refine (mem y).2 ⟨_, _, hL₀.mem_iff.2 fun w hw ↦ ?_, hy⟩
  have h' := h (D.ι *ᵥ w) ((mem _).2 ⟨0, w, hw, by simp⟩)
  rw [← hy, mulVec_add, dotProduct_add, form_ι_k, zero_add, form_ι_ι] at h'
  exact h'

variable (D) in
/-- **Lagrangians through the frame `k`.** For a splitting `D` of `A` over the core `A₀`, the
Lagrangians of `A₀` correspond to the Lagrangians of `A` that contain the span of `k`: `L₀` goes to
the span of `k` and `ι L₀`, and `L` goes back to its preimage under `ι`. -/
def lagrangianEquiv : {L₀ : Submodule R (n₀ → R) // A₀.IsLagrangian L₀} ≃
    {L : Submodule R (n → R) // A.IsLagrangian L ∧ LinearMap.range D.k.mulVecLin ≤ L} where
  toFun L₀ := ⟨LinearMap.range D.k.mulVecLin ⊔ L₀.val.map D.ι.mulVecLin,
    isLagrangian_sup_map L₀.property, le_sup_left⟩
  invFun L := ⟨L.val.comap D.ι.mulVecLin, isLagrangian_comap L.property.1 L.property.2⟩
  left_inv L₀ := Subtype.ext <| (L₀.property.eq_of_le
    (isLagrangian_comap (isLagrangian_sup_map L₀.property) le_sup_left)
      fun _ hw ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem hw)).symm
  right_inv L := Subtype.ext <|
    (isLagrangian_sup_map (isLagrangian_comap L.property.1 L.property.2)).eq_of_le
      L.property.1 (sup_le L.property.2 (Submodule.map_comap_le _ _))

variable (D)

@[simp]
theorem coe_lagrangianEquiv_apply (L₀ : {L₀ : Submodule R (n₀ → R) // A₀.IsLagrangian L₀}) :
    (D.lagrangianEquiv L₀ : Submodule R (n → R)) =
      LinearMap.range D.k.mulVecLin ⊔ L₀.val.map D.ι.mulVecLin :=
  (rfl)

@[simp]
theorem coe_lagrangianEquiv_symm_apply
    (L : {L : Submodule R (n → R) // A.IsLagrangian L ∧ LinearMap.range D.k.mulVecLin ≤ L}) :
    (D.lagrangianEquiv.symm L : Submodule R (n₀ → R)) = L.val.comap D.ι.mulVecLin :=
  (rfl)

/-- The Lagrangian of the composite of `D` with a complete splitting `P₀` of the core is the span
of `k` and the image under `ι` of the Lagrangian of `P₀`. -/
theorem lagrangian_comp (P₀ : CompleteSplitting A₀ q) :
    CompleteSplitting.lagrangian (D.comp P₀) =
      LinearMap.range D.k.mulVecLin ⊔ P₀.lagrangian.map D.ι.mulVecLin := by
  rw [CompleteSplitting.lagrangian_def, CompleteSplitting.lagrangian_def, comp_k,
    range_mulVecLin_fromCols, mulVecLin_mul, LinearMap.range_comp]

end TauCeti.IsotropicSplitting
