/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components

/-!
# The block successor of the adelic unitary groups

Along the bijection `TauCeti.finSumUnitEquiv n : Fin n ⊕ Unit ≃ Fin (n + 1)`, which keeps the
first `n` indices and sends the extra index to the last one, the archimedean unitary group of the
orthogonal sum of `n` and one definite line becomes `U(n + 1)^Φ`
(`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`), and the block diagonal point `diag(z, 1)`
becomes the block inclusion `TauCeti.glBlockSucc` of `z`. On the finite adelic unitary groups,
`TauCeti.finiteAdelicUnitaryGroup.blockSuccHom` is the continuous injective homomorphism
`g ↦ glBlockSucc g` from `G_f(Fin n)` into `G_f(Fin (n + 1))`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`: `G_∞(1 ⊕ 1) ≃ₜ* G_∞(1)` from
  `Fin n ⊕ Unit` to `Fin (n + 1)`.
* `TauCeti.finiteAdelicUnitaryGroup.blockSuccHom`: `G_f(Fin n) →* G_f(Fin (n + 1))` placing a
  matrix in the upper-left block and fixing the last basis vector.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.coe_blockSuccEquiv_sumHom`: `diag(z, 1)` becomes
  `glBlockSucc z`.
* `TauCeti.CMType.unitaryAt_blockSuccEquiv_sumHom`: the same for the components read through a CM
  type.
* `TauCeti.finiteAdelicUnitaryGroup.coe_blockSuccHom`,
  `TauCeti.finiteAdelicUnitaryGroup.reindexGL_sumHom_one`,
  `TauCeti.finiteAdelicUnitaryGroup.blockSuccHom_injective`,
  `TauCeti.finiteAdelicUnitaryGroup.continuous_blockSuccHom`: the finite block inclusion acts as
  `glBlockSucc`, agrees with the reindexing of `sumHom (g, 1)`, is injective, and is continuous.

## Attribution

Adapted from the block embedding `New.G.blockEmb` (a sum followed by a reindexing) of
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC), and `New.Data.borderU` of `grh/src/New/UpperBound/Objects/Columns.lean`.
-/

public section

open IsDedekindDomain Matrix NumberField

namespace TauCeti

namespace infiniteAdelicUnitaryGroup

section Reindex

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

variable (E) in
/-- The isomorphism of topological groups `G_∞(1 ⊕ 1) ≃ₜ* G_∞(1)` from the group of the orthogonal
sum of `n` and one definite line to `U(n + 1)^Φ`, reindexing along `finSumUnitEquiv n`. -/
noncomputable def blockSuccEquiv (n : ℕ) :
    infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ)) ≃ₜ*
      infiniteAdelicUnitaryGroup E (1 : Fin (n + 1) → ℤˣ) :=
  reindexEquiv E (finSumUnitEquiv n) (by simp)

/-- `blockSuccEquiv E n` reindexes the matrix along `finSumUnitEquiv n`. -/
@[simp]
theorem coe_blockSuccEquiv (n : ℕ)
    (g : infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ))) :
    (blockSuccEquiv E n g : GL (Fin (n + 1)) (InfiniteAdeleRing E)) =
      (finSumUnitEquiv n).reindexGL _ g :=
  coe_reindexEquiv ..

/-- The inverse of `blockSuccEquiv E n` reindexes the matrix along `(finSumUnitEquiv n).symm`. -/
@[simp]
theorem coe_blockSuccEquiv_symm (n : ℕ)
    (g : infiniteAdelicUnitaryGroup E (1 : Fin (n + 1) → ℤˣ)) :
    ((blockSuccEquiv E n).symm g : GL (Fin n ⊕ Unit) (InfiniteAdeleRing E)) =
      (finSumUnitEquiv n).symm.reindexGL _ g :=
  coe_reindexEquiv_symm ..

end Reindex

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- `blockSuccEquiv E n` sends the block diagonal point `diag(z, 1)` to the block inclusion
`glBlockSucc z`. -/
theorem coe_blockSuccEquiv_sumHom {n : ℕ} (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    (blockSuccEquiv E n (sumHom E 1 1 (z, 1)) : GL (Fin (n + 1)) (InfiniteAdeleRing E)) =
      glBlockSucc _ n (z : GL (Fin n) (InfiniteAdeleRing E)) :=
  Units.ext <| by
    rw [coe_blockSuccEquiv, Equiv.coe_reindexGL, coe_sumHom, coe_fromBlocksGL, coe_glBlockSucc]
    simpa only [OneMemClass.coe_one, Units.val_one] using
      submatrix_fromBlocks_finSumUnitEquiv_symm _

end infiniteAdelicUnitaryGroup

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- Read through the CM type, the block diagonal point `diag(z, 1)` of `G_∞(1 ⊕ 1)` has the
components `glBlockSucc` of those of `z` in `U(n + 1)^Φ`. -/
theorem unitaryAt_blockSuccEquiv_sumHom (w : InfinitePlace E) {n : ℕ}
    (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    (Φ.unitaryAt w 1 (infiniteAdelicUnitaryGroup.blockSuccEquiv E n
        (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1))) : GL (Fin (n + 1)) ℂ) =
      glBlockSucc ℂ n (Φ.unitaryAt w 1 z : GL (Fin n) ℂ) :=
  Units.ext <| by
    rw [coe_unitaryAt, infiniteAdelicUnitaryGroup.coe_blockSuccEquiv_sumHom, coe_glBlockSucc,
      coe_glBlockSucc, coe_unitaryAt, map_blockSucc (map_zero _) (map_one _)]

end CMType

namespace finiteAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (n : ℕ)

/-- The block inclusion `G_f(Fin n) →* G_f(Fin (n + 1))` placing a finite adelic unitary matrix in
the upper-left block and fixing the last basis vector. -/
noncomputable def blockSuccHom :
    finiteAdelicUnitaryGroup E (Fin n) →* finiteAdelicUnitaryGroup E (Fin (n + 1)) :=
  ((glBlockSucc (FiniteAdeleRing (𝓞 E) E) n).comp
    (finiteAdelicUnitaryGroup E (Fin n)).subtype).codRestrict
      (finiteAdelicUnitaryGroup E (Fin (n + 1))) fun g ↦
    glBlockSucc_mem_unitarySubgroup (FiniteAdeleRing (𝓞 E) E) n g.property

/-- The finite block inclusion acts on matrices as `glBlockSucc`. -/
@[simp]
theorem coe_blockSuccHom (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (blockSuccHom E n g : GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 E) E)) =
      glBlockSucc (FiniteAdeleRing (𝓞 E) E) n g :=
  (rfl)

/-- Reindexing the finite adelic block-diagonal point `diag(g, 1)` along `finSumUnitEquiv n` gives
`blockSuccHom E n g`. -/
theorem reindexGL_sumHom_one (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (finSumUnitEquiv n).reindexGL (FiniteAdeleRing (𝓞 E) E)
        (finiteAdelicUnitaryGroup.sumHom E (Fin n) Unit (g, 1) :
          GL (Fin n ⊕ Unit) (FiniteAdeleRing (𝓞 E) E)) =
      (blockSuccHom E n g : GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 E) E)) :=
  Units.ext <| by
    rw [Equiv.coe_reindexGL, finiteAdelicUnitaryGroup.coe_sumHom, coe_fromBlocksGL,
      coe_blockSuccHom, coe_glBlockSucc]
    simpa only [OneMemClass.coe_one, Units.val_one] using
      submatrix_fromBlocks_finSumUnitEquiv_symm _

/-- The finite block inclusion is injective. -/
theorem blockSuccHom_injective : Function.Injective (blockSuccHom E n) := fun g h hgh ↦
  Subtype.ext <| glBlockSucc_injective (FiniteAdeleRing (𝓞 E) E) n <| by
    simpa only [coe_blockSuccHom] using congrArg Subtype.val hgh

/-- The finite block inclusion is continuous. -/
@[fun_prop]
theorem continuous_blockSuccHom : Continuous (blockSuccHom E n) := by
  refine continuous_induced_rng.2 ?_
  exact ((map_continuous (GeneralLinearGroup.reindexContinuousMulEquiv (FiniteAdeleRing (𝓞 E) E)
    (finSumUnitEquiv n))).comp (continuous_subtypeVal.comp
      ((finiteAdelicUnitaryGroup.continuous_sumHom (E := E) (ι := Fin n) (κ := Unit)).comp
        (continuous_id.prodMk continuous_const)))).congr fun g ↦ by
    simpa only [Function.comp_apply, id_eq, GeneralLinearGroup.coe_reindexContinuousMulEquiv] using
      reindexGL_sumHom_one E n g

end finiteAdelicUnitaryGroup

end TauCeti
