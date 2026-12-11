/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The adelic unitary group preserves Haar measure

The adelic unitary group `G(s) = G_∞(s) × G_f` acts on the adelic vectors
`𝔸^ι = E_∞^ι × 𝔸_f^ι` componentwise by matrices, and preserves every additive Haar measure on
them. An invertible matrix `g` over `E_∞` or over `𝔸_f` scales Haar measure on column vectors by
the Haar character of its determinant `d`. For `g` in `G_∞(s)` or `G_f`, `d` is a unitary scalar,
`star d * d = 1`, and conjugation is a continuous ring involution, so `d` has character one
(`MeasureTheory.distribHaarChar_eq_one_of_mem_unitary`). On the product, the Haar character is
the product of the characters of the two components.

In particular `G(s)` preserves the measure `TauCeti.WeilData.vacuumMeasure` of the adelic vacuum,
an additive Haar measure (`TauCeti.WeilData.isAddHaarMeasure_vacuumMeasure`): this is the
invariance of the measure required of a Weil multiplier of `G(s)`
(`TauCeti.HeisenbergDatum.Multiplier.measurePreserving_smul`). Together with the invariance of
the adelic Heisenberg datum `β_s` of `t = j/2` (`TauCeti.adelicHeisenbergDatum_smul_smul`) and
the properties of the adelic multiplier `Δ` (`TauCeti.WeilData.weilMultiplier`), it makes
`(G(s), Δ)` a multiplier for `(β_s, μ)` (`TauCeti.WeilData.adelicMultiplier`).

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.distribHaarChar_eq_one`,
  `TauCeti.finiteAdelicUnitaryGroup.distribHaarChar_eq_one`: every element of `G_∞(s)`, resp.
  `G_f`, has Haar character `1` on `E_∞^ι`, resp. `𝔸_f^ι`.
* `TauCeti.infiniteAdelicUnitaryGroup.measurePreserving_smul`,
  `TauCeti.finiteAdelicUnitaryGroup.measurePreserving_smul`: hence it preserves every additive
  Haar measure there.
* `TauCeti.adelicUnitaryGroup.distribHaarChar_eq_one`,
  `TauCeti.adelicUnitaryGroup.measurePreserving_smul`: every `g ∈ G(s)` has Haar character `1` on
  `𝔸^ι`, and preserves every additive Haar measure on `𝔸^ι`.

## Main definitions

* `TauCeti.WeilData.adelicMultiplier`: the adelic multiplier `Δ` of `G(s)`, as a multiplier for
  the adelic Heisenberg datum `β_s` and the measure `μ` of the adelic vacuum.

## Attribution

The invariance of the measure of the adelic vacuum under `G(s)` is part of the action
`New.adelicAction` in `src/Lib/Weil/Construction/AdelicRepresentation.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC). The statements and proofs here, through Haar characters, are written
independently.
-/

public section

open IsDedekindDomain MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

/-- **An archimedean adelic unitary matrix has Haar character one** on `E_∞^ι`: the Haar
character of an invertible matrix over `E_∞` is that of its determinant, a unitary scalar. -/
theorem distribHaarChar_eq_one (g : infiniteAdelicUnitaryGroup E s) :
    distribHaarChar (ι → InfiniteAdeleRing E) (g : GL ι (InfiniteAdeleRing E)) = 1 := by
  rw [GeneralLinearGroup.distribHaarChar_pi_infiniteAdeleRing,
    ← GlobalNumberFields.distribHaarChar_infiniteAdeleRing]
  refine distribHaarChar_eq_one_of_mem_unitary ?_
  rw [GeneralLinearGroup.val_det_apply]
  exact det_mem_unitary_of_mem_unitaryGroupOf (isUnit_diagonal_intCast_units s) g.property

/-- **The archimedean adelic unitary group preserves Haar measure** on `E_∞^ι`: every
`g ∈ G_∞(s)` preserves every additive Haar measure `μ` on `E_∞^ι`. -/
theorem measurePreserving_smul (μ : Measure (ι → InfiniteAdeleRing E)) [μ.IsAddHaarMeasure]
    (g : infiniteAdelicUnitaryGroup E s) :
    MeasurePreserving (g • · : (ι → InfiniteAdeleRing E) → ι → InfiniteAdeleRing E) μ μ := by
  -- `g` acts through its image in `GL`.
  simpa only [Subgroup.smul_def] using
    μ.measurePreserving_smul_of_distribHaarChar_eq_one (g := (g : GL ι (InfiniteAdeleRing E)))
      (distribHaarChar_eq_one g)

end infiniteAdelicUnitaryGroup

namespace finiteAdelicUnitaryGroup

/-- **A finite adelic unitary matrix has Haar character one** on `𝔸_f^ι`: the Haar character
of an invertible matrix over `𝔸_f` is that of its determinant, a unitary scalar. -/
theorem distribHaarChar_eq_one (g : finiteAdelicUnitaryGroup E ι) :
    distribHaarChar (ι → 𝔸ᶠ[E]) (g : GL ι 𝔸ᶠ[E]) = 1 := by
  rw [GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det]
  refine distribHaarChar_eq_one_of_mem_unitary ?_
  rw [GeneralLinearGroup.val_det_apply]
  exact det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property)

/-- **The finite adelic unitary group preserves Haar measure** on `𝔸_f^ι`: every `g ∈ G_f`
preserves every additive Haar measure `μ` on `𝔸_f^ι`. -/
theorem measurePreserving_smul (μ : Measure (ι → 𝔸ᶠ[E])) [μ.IsAddHaarMeasure]
    (g : finiteAdelicUnitaryGroup E ι) :
    MeasurePreserving (g • · : (ι → 𝔸ᶠ[E]) → ι → 𝔸ᶠ[E]) μ μ := by
  -- `g` acts through its image in `GL`.
  simpa only [Subgroup.smul_def] using
    μ.measurePreserving_smul_of_distribHaarChar_eq_one (g := (g : GL ι 𝔸ᶠ[E]))
      (distribHaarChar_eq_one g)

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

/-- **The adelic unitary group has Haar character one** on `𝔸^ι = E_∞^ι × 𝔸_f^ι`: the character
of the componentwise action is the product of the characters of `g_∞` on `E_∞^ι` and of `g_f` on
`𝔸_f^ι`. -/
theorem distribHaarChar_eq_one (g : adelicUnitaryGroup E s) :
    distribHaarChar ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) g = 1 := by
  -- On each factor `g` acts as the matrix `g_∞`, resp. `g_f` (`smul_infinite_def`,
  -- `smul_finite_def`, `Subgroup.smul_def`), so it has the same Haar character there.
  have h_inf : distribHaarChar (ι → InfiniteAdeleRing E) g = distribHaarChar
      (ι → InfiniteAdeleRing E) (infinitePart E s g : GL ι (InfiniteAdeleRing E)) :=
    (ContinuousAddEquiv.refl _).distribHaarChar_eq g _ fun x ↦ by
      rw [ContinuousAddEquiv.refl_apply, ContinuousAddEquiv.refl_apply, smul_infinite_def,
        Subgroup.smul_def]
  have h_fin : distribHaarChar (ι → 𝔸ᶠ[E]) g =
      distribHaarChar (ι → 𝔸ᶠ[E]) (finitePart E s g : GL ι 𝔸ᶠ[E]) :=
    (ContinuousAddEquiv.refl _).distribHaarChar_eq g _ fun x ↦ by
      rw [ContinuousAddEquiv.refl_apply, ContinuousAddEquiv.refl_apply, smul_finite_def,
        Subgroup.smul_def]
  rw [distribHaarChar_prod, h_inf, h_fin, infiniteAdelicUnitaryGroup.distribHaarChar_eq_one,
    finiteAdelicUnitaryGroup.distribHaarChar_eq_one, mul_one]

/-- **The adelic unitary group preserves Haar measure** on the adelic vectors: every
`g ∈ G(s)` preserves every additive Haar measure `μ` on `𝔸^ι = E_∞^ι × 𝔸_f^ι`, for instance the
measure `TauCeti.WeilData.vacuumMeasure` of the adelic vacuum. -/
theorem measurePreserving_smul (μ : Measure ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
    [μ.IsAddHaarMeasure] (g : adelicUnitaryGroup E s) :
    MeasurePreserving (g • · : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) → _) μ μ :=
  μ.measurePreserving_smul_of_distribHaarChar_eq_one (distribHaarChar_eq_one g)

end adelicUnitaryGroup

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ)

variable (s) in
/-- The **adelic multiplier of `G(s)`** for the adelic Heisenberg datum `β_s` of `t = j/2` and
the measure `μ` of the adelic vacuum: `g ↦ Δ(g)` (`TauCeti.WeilData.weilMultiplier`), where
`G(s)` acts on `𝔸^ι` by matrices, preserving `β_s` and `μ`. -/
noncomputable def adelicMultiplier :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).Multiplier
      (W.vacuumMeasure ι) (adelicUnitaryGroup E s) where
  toFun := W.weilMultiplier
  apply_smul_smul := adelicHeisenbergDatum_smul_smul _ _
  measurePreserving_smul := adelicUnitaryGroup.measurePreserving_smul _
  continuous_toFun := W.continuous_weilMultiplier
  map_one' := W.weilMultiplier_one
  map_inv' := W.weilMultiplier_inv

/-- The multiplier of `g ∈ G(s)` is `Δ(g)`. -/
theorem adelicMultiplier_apply (g : adelicUnitaryGroup E s) :
    W.adelicMultiplier s g = W.weilMultiplier g := (rfl)

end WeilData

end TauCeti
