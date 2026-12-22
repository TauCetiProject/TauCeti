/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Adelic matrices of an orthogonal sum

The adelic matrix of the element `diag(g, g′)` of the adelic unitary group `G(Sum.elim s s′)` is
block diagonal. It follows that `G(s) × G(s′)` and its first factor `G(s)` are closed subgroups of
`G(Sum.elim s s′)`. The cosets of `G(s)` are indexed by the right block of columns of the adelic
matrix.

## Main results

* `TauCeti.adelicUnitaryGroup.toAdeleMatrix_sumHom`: the adelic matrix of `diag(g, g′)`.
* `TauCeti.adelicUnitaryGroup.isClosedEmbedding_sumHom`,
  `TauCeti.adelicUnitaryGroup.isClosedEmbedding_sumHom_comp_inl`: `(g, g′) ↦ diag(g, g′)` and
  `g ↦ diag(g, 1)` are closed embeddings.
* `TauCeti.adelicUnitaryGroup.continuous_sumHom_mul_const`: `g ↦ diag(g, g′) h` is continuous.
* `TauCeti.adelicUnitaryGroup.toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom`: two elements
  of `G(Sum.elim s s′)` have the same right block of columns exactly when they differ on the right
  by `diag(u, 1)` with `u ∈ G(s)`.

## Attribution

Adapted from `New.SiegelWeil.isClosedEmbedding_secondBlock` and
`New.SiegelWeil.mem_range_secondBlock` in `src/Lib/Weil/Periods/DescentVanishing.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the spaces are
definite standard spaces and the subgroup is the second block; here the signs are arbitrary.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField Topology
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The adelic matrix of `diag(g, g′)` is block diagonal. -/
@[simp]
theorem toAdeleMatrix_sumHom (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    toAdeleMatrix E _ (sumHom E s s' (g, g')) =
      fromBlocks (toAdeleMatrix E s g) 0 0 (toAdeleMatrix E s' g') := by
  refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_ <;>
    rcases i with i | i <;> rcases j with j | j <;> simp

/-- `G(s) × G(s′)` is a closed subgroup of `G(Sum.elim s s′)`: the block-diagonal embedding is a
closed embedding. -/
theorem isClosedEmbedding_sumHom : IsClosedEmbedding (sumHom E s s') := by
  let B (p : Matrix ι ι 𝔸[E] × Matrix κ κ 𝔸[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[E] :=
    fromBlocks p.1 0 0 p.2
  have hB : IsClosedEmbedding B :=
    Function.LeftInverse.isClosedEmbedding (f := fun M ↦ (M.toBlocks₁₁, M.toBlocks₂₂))
      (fun p ↦ by simp [B])
      ((continuous_id.matrix_submatrix Sum.inl Sum.inl).prodMk
        (continuous_id.matrix_submatrix Sum.inr Sum.inr))
      (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd)
  rw [← (isClosedEmbedding_toAdeleMatrix (E := E) (Sum.elim s s')).of_comp_iff]
  convert hB.comp ((isClosedEmbedding_toAdeleMatrix (E := E) s).prodMap
    (isClosedEmbedding_toAdeleMatrix (E := E) s')) using 1
  exact funext fun p ↦ toAdeleMatrix_sumHom p.1 p.2

/-- The first summand `g ↦ diag(g, 1)` is a closed subgroup of `G(Sum.elim s s′)`. -/
theorem isClosedEmbedding_sumHom_comp_inl :
    IsClosedEmbedding ((sumHom E s s').comp (MonoidHom.inl _ _)) :=
  isClosedEmbedding_sumHom.comp <|
    Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)

/-- For fixed `g′` and `h`, the element `diag(g, g′) h` depends continuously on `g`. -/
@[fun_prop]
theorem continuous_sumHom_mul_const (g' : adelicUnitaryGroup E s')
    (h : adelicUnitaryGroup E (Sum.elim s s')) :
    Continuous fun g : adelicUnitaryGroup E s ↦ sumHom E s s' (g, g') * h :=
  (isClosedEmbedding_sumHom.continuous.comp (continuous_id.prodMk continuous_const)).mul
    continuous_const

/-- **Right columns index the cosets of the first summand**: two elements of `G(Sum.elim s s′)` have
the same right block of columns, as adelic matrices, exactly when they differ on the right by
`diag(u, 1)` for some `u ∈ G(s)`. -/
theorem toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom
    (g h : adelicUnitaryGroup E (Sum.elim s s')) :
    (toAdeleMatrix E _ g).toCols₂ = (toAdeleMatrix E _ h).toCols₂ ↔
      ∃ u : adelicUnitaryGroup E s, g⁻¹ * h = sumHom E s s' (u, 1) := by
  constructor
  · intro hcols
    have hinf : (g.val.1 : Matrix (ι ⊕ κ) (ι ⊕ κ) (InfiniteAdeleRing E)).toCols₂ =
        (h.val.1 : Matrix (ι ⊕ κ) (ι ⊕ κ) (InfiniteAdeleRing E)).toCols₂ := by
      refine Matrix.ext fun i j ↦ ?_
      simpa using congrArg Prod.fst (congrFun₂ hcols i j)
    have hfin : (g.val.2 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₂ =
        (h.val.2 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₂ := by
      refine Matrix.ext fun i j ↦ ?_
      simpa using congrArg Prod.snd (congrFun₂ hcols i j)
    -- Each component of `G(Sum.elim s s′)` is the unitary group of a block-diagonal form.
    have memInf (k : adelicUnitaryGroup E (Sum.elim s s')) :
        k.val.1 ∈ unitaryGroupOf (fromBlocks
          (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) 0 0
          (diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E))) := by
      have hk := (Subgroup.mem_prod.1 k.property).1
      rwa [infiniteAdelicUnitaryGroup,
        diagonal_comp_sumElim (fun u : ℤˣ ↦ ((u : ℤ) : InfiniteAdeleRing E))] at hk
    have memFin (k : adelicUnitaryGroup E (Sum.elim s s')) :
        k.val.2 ∈ unitaryGroupOf
          (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix κ κ 𝔸ᶠ[E])) := by
      have hk := (Subgroup.mem_prod.1 k.property).2
      rwa [finiteAdelicUnitaryGroup, ← unitaryGroupOf_one, ← fromBlocks_one] at hk
    have hreg : IsLeftRegular (diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) := by
      refine IsUnit.isRegular ?_ |>.left
      rw [isUnit_diagonal, Pi.isUnit_iff]
      exact fun i ↦ (s' i).isUnit.map (Int.castRingHom _)
    obtain ⟨a, ha⟩ := (unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl hreg
      ⟨_, memInf g⟩ ⟨_, memInf h⟩).1 hinf
    obtain ⟨b, hb⟩ := (unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl
      isRegular_one.left ⟨_, memFin g⟩ ⟨_, memFin h⟩).1 hfin
    refine ⟨⟨(a, b), Subgroup.mem_prod.2 ⟨a.property, ?_⟩⟩, ?_⟩
    · simpa only [finiteAdelicUnitaryGroup, unitaryGroupOf_one] using b.property
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · simpa using (congrArg Subtype.val ha).symm
      · simpa using (congrArg Subtype.val hb).symm
  · rintro ⟨u, hu⟩
    have hdiag : (toAdeleMatrix E _ (sumHom E s s' (u, 1))).toCols₂ =
        (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[E]).toCols₂ := by
      refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_ <;>
        rcases i with i | i <;> simp [Matrix.one_apply, apply_ite Prod.fst, apply_ite Prod.snd]
    rw [← mul_inv_cancel_left g h, hu, map_mul, toCols₂_mul, hdiag, ← toCols₂_mul, Matrix.mul_one]

end TauCeti.adelicUnitaryGroup
