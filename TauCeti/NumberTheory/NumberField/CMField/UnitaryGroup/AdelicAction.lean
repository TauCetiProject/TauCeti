/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# The action of the adelic unitary group on adelic vectors

The adelic unitary group `G(s) = G_∞(s) × G_f` acts on the adelic vectors
`𝔸^ι = E_∞^ι × 𝔸_f^ι` componentwise by matrices. The action preserves the adelic Heisenberg
datum `β_s (x, y) = ψ (t · y* ε_s x)`: the infinite component preserves the form `ε_s = diag(s)`
by definition of `G_∞(s)`, and the finite component is unitary. This is the invariance of the
datum required of the Weil multiplier of `G(s)`.

The action is adapted from the instance `DistribMulAction (New.G E s) (n → 𝔸 E)`, here on
`E_∞^ι × 𝔸_f^ι`, and its invariance is the `beta_smul` field of `New.adelicAction`, both in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` of [lsernau/grh-lean][weil] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[weil]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean

## Main declarations

* `TauCeti.adelicUnitaryGroup.instDistribMulActionInfinite`, `instDistribMulActionFinite`:
  `G(s)` acts on `E_∞^ι` and `𝔸_f^ι` through its components, hence on `𝔸^ι` componentwise, and
  the action is continuous componentwise (`instContinuousSMulInfinite`,
  `instContinuousSMulFinite`).
* `TauCeti.infiniteHeisenbergDatum_unitary_smul_smul`,
  `TauCeti.finiteHeisenbergDatum_unitary_smul_smul`: the infinite and finite data are invariant
  under `G_∞(s)` and `G_f`.
* `TauCeti.adelicUnitaryGroup.smul_def`: `g • (x_∞, x_f) = (g_∞ • x_∞, g_f • x_f)`, through
  `adelicUnitaryGroup.infinitePart` and `adelicUnitaryGroup.finitePart`, and
  `TauCeti.adelicUnitaryGroup.smul_eq_mulVec`: `g • (x_∞, x_f) = (g_∞ *ᵥ x_∞, g_f *ᵥ x_f)`.
* `TauCeti.adelicHeisenbergDatum_smul_smul`: the adelic datum is invariant under `G(s)`.
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- The infinite Heisenberg datum of signs `s` is invariant under `G_∞(s)`. -/
@[simp↓]
theorem infiniteHeisenbergDatum_unitary_smul_smul (t : InfiniteAdeleRing E)
    (ht : t ∈ skewAdjoint (InfiniteAdeleRing E)) (g : infiniteAdelicUnitaryGroup E s)
    (x y : ι → InfiniteAdeleRing E) :
    infiniteHeisenbergDatum ι t ht s (g • x) (g • y) = infiniteHeisenbergDatum ι t ht s x y := by
  simp only [Subgroup.smul_def, infiniteHeisenbergDatum_apply, Units.smul_def,
    Matrix.smul_eq_mulVec, mem_unitaryGroupOf_iff_forall_dotProduct.mp g.property]

/-- The finite Heisenberg datum is invariant under the finite adelic unitary group `G_f`. -/
@[simp↓]
theorem finiteHeisenbergDatum_unitary_smul_smul (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E])
    (g : finiteAdelicUnitaryGroup E ι) (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht (g • x) (g • y) = finiteHeisenbergDatum ι t ht x y := by
  simp only [Subgroup.smul_def, finiteHeisenbergDatum_apply, Units.smul_def,
    Matrix.smul_eq_mulVec, star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property)]

namespace adelicUnitaryGroup

/-- The adelic unitary group `G(s)` acts on `E_∞^ι` by matrices, through its infinite
component `g_∞`. -/
noncomputable instance instDistribMulActionInfinite :
    DistribMulAction (adelicUnitaryGroup E s) (ι → InfiniteAdeleRing E) :=
  DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype)

/-- The adelic unitary group `G(s)` acts on `𝔸_f^ι` by matrices, through its finite
component `g_f`. Together with `instDistribMulActionInfinite`, `G(s)` acts on the adelic vectors
`𝔸^ι = E_∞^ι × 𝔸_f^ι` componentwise (`Prod.distribMulAction`),
`(g_∞, g_f) • (x_∞, x_f) = (g_∞ x_∞, g_f x_f)`. -/
noncomputable instance instDistribMulActionFinite :
    DistribMulAction (adelicUnitaryGroup E s) (ι → 𝔸ᶠ[E]) :=
  DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp (adelicUnitaryGroup E s).subtype)

/-- `g ∈ G(s)` acts on `E_∞^ι` through its infinite component `g_∞ ∈ G_∞(s)`. -/
@[simp]
theorem smul_infinite_def (g : adelicUnitaryGroup E s) (x : ι → InfiniteAdeleRing E) :
    g • x = infinitePart E s g • x := by
  rw [Subgroup.smul_def, coe_infinitePart]
  -- `instDistribMulActionInfinite` acts through the first projection.
  rfl

/-- `g ∈ G(s)` acts on `𝔸_f^ι` through its finite component `g_f ∈ G_f`. -/
@[simp]
theorem smul_finite_def (g : adelicUnitaryGroup E s) (x : ι → 𝔸ᶠ[E]) :
    g • x = finitePart E s g • x := by
  rw [Subgroup.smul_def, coe_finitePart]
  -- `instDistribMulActionFinite` acts through the second projection.
  rfl

/-- `g ∈ G(s)` acts on `𝔸^ι = E_∞^ι × 𝔸_f^ι` by `(g_∞ x_∞, g_f x_f)`. -/
theorem smul_def (g : adelicUnitaryGroup E s) (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    g • x = (infinitePart E s g • x.1, finitePart E s g • x.2) :=
  Prod.ext (smul_infinite_def g x.1) (smul_finite_def g x.2)

/-- `g ∈ G(s)` acts on `𝔸^ι = E_∞^ι × 𝔸_f^ι` by matrix-vector multiplication in each component:
`g • (x_∞, x_f) = (g_∞ *ᵥ x_∞, g_f *ᵥ x_f)`. -/
theorem smul_eq_mulVec (g : adelicUnitaryGroup E s)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    g • x = (((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι _) *ᵥ x.1,
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι _) *ᵥ x.2) := by
  rw [smul_def, Subgroup.smul_def, Subgroup.smul_def, coe_infinitePart, coe_finitePart,
    Units.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.smul_eq_mulVec]

/-- The action of `G(s)` on `E_∞^ι` is jointly continuous. -/
instance instContinuousSMulInfinite :
    ContinuousSMul (adelicUnitaryGroup E s) (ι → InfiniteAdeleRing E) where
  continuous_smul := by
    simp only [smul_infinite_def, Subgroup.smul_def, coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec]
    fun_prop

/-- The action of `G(s)` on `𝔸_f^ι` is jointly continuous; with `instContinuousSMulInfinite`,
`Prod.continuousSMul` makes the action on `𝔸^ι` jointly continuous. -/
instance instContinuousSMulFinite : ContinuousSMul (adelicUnitaryGroup E s) (ι → 𝔸ᶠ[E]) where
  continuous_smul := by
    simp only [smul_finite_def, Subgroup.smul_def, coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec]
    fun_prop

end adelicUnitaryGroup

/-- **The adelic Heisenberg datum is invariant under `G(s)`**:
`β_s (g x, g y) = β_s (x, y)`. -/
@[simp↓]
theorem adelicHeisenbergDatum_smul_smul (t : E) (ht : t ∈ skewAdjoint E)
    (g : adelicUnitaryGroup E s) (x y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s (g • x) (g • y) = adelicHeisenbergDatum ι t ht s x y := by
  simp only [adelicHeisenbergDatum_eq_prod, HeisenbergDatum.prod_apply, adelicUnitaryGroup.smul_def,
    infiniteHeisenbergDatum_unitary_smul_smul, finiteHeisenbergDatum_unitary_smul_smul]

end TauCeti
