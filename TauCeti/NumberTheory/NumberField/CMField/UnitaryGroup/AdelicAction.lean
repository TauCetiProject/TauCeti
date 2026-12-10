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
  the action is continuous (`TauCeti.adelicUnitaryGroup.instContinuousSMul`).
* `TauCeti.infiniteHeisenbergDatum_smul_smul_of_mem`,
  `TauCeti.finiteHeisenbergDatum_smul_smul_of_mem`: the infinite and finite data are invariant
  under `G_∞(s)` and `G_f`.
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
theorem infiniteHeisenbergDatum_smul_smul_of_mem (t : InfiniteAdeleRing E)
    (ht : t ∈ skewAdjoint (InfiniteAdeleRing E)) {g : GL ι (InfiniteAdeleRing E)}
    (hg : g ∈ infiniteAdelicUnitaryGroup E s) (x y : ι → InfiniteAdeleRing E) :
    infiniteHeisenbergDatum ι t ht s (g • x) (g • y) = infiniteHeisenbergDatum ι t ht s x y := by
  simp only [infiniteHeisenbergDatum_apply, Units.smul_def, Matrix.smul_eq_mulVec,
    mem_unitaryGroupOf_iff_forall_dotProduct.mp hg]

/-- The finite Heisenberg datum is invariant under the finite adelic unitary group `G_f`. -/
theorem finiteHeisenbergDatum_smul_smul_of_mem (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E])
    {g : GL ι 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E ι) (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht (g • x) (g • y) = finiteHeisenbergDatum ι t ht x y := by
  simp only [finiteHeisenbergDatum_apply, Units.smul_def, Matrix.smul_eq_mulVec,
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg)]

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

@[simp]
theorem smul_infinite_def (g : adelicUnitaryGroup E s) (x : ι → InfiniteAdeleRing E) :
    g • x = (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 • x :=
  (rfl)

@[simp]
theorem smul_finite_def (g : adelicUnitaryGroup E s) (x : ι → 𝔸ᶠ[E]) :
    g • x = (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 • x :=
  (rfl)

theorem smul_def (g : adelicUnitaryGroup E s) (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    g • x = ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 • x.1,
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 • x.2) :=
  (rfl)

/-- The action of `G(s)` on `𝔸^ι` is jointly continuous. -/
instance instContinuousSMul :
    ContinuousSMul (adelicUnitaryGroup E s) ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) where
  continuous_smul := by
    simp only [smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
    fun_prop

end adelicUnitaryGroup

/-- **The adelic Heisenberg datum is invariant under `G(s)`**:
`β_s (g x, g y) = β_s (x, y)`. -/
theorem adelicHeisenbergDatum_smul_smul (t : E) (ht : t ∈ skewAdjoint E)
    (g : adelicUnitaryGroup E s) (x y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s (g • x) (g • y) = adelicHeisenbergDatum ι t ht s x y := by
  -- The two factors are the infinite and finite data of `t`, invariant under `g_∞` and `g_f`.
  have hinf := infiniteHeisenbergDatum_smul_smul_of_mem (algebraMap E (InfiniteAdeleRing E) t)
    (by rw [Algebra.algebraMap_eq_smul_one]; exact (IsSelfAdjoint.one _).smul_mem_skewAdjoint ht)
    g.property.1 x.1 y.1
  have hfin := finiteHeisenbergDatum_smul_smul_of_mem (algebraMap E 𝔸ᶠ[E] t)
    (by rw [Algebra.algebraMap_eq_smul_one]; exact (IsSelfAdjoint.one _).smul_mem_skewAdjoint ht)
    g.property.2 x.2 y.2
  rw [infiniteHeisenbergDatum_apply, infiniteHeisenbergDatum_apply] at hinf
  rw [finiteHeisenbergDatum_apply, finiteHeisenbergDatum_apply] at hfin
  rw [adelicHeisenbergDatum_apply, adelicHeisenbergDatum_apply, adelicUnitaryGroup.smul_def,
    adelicUnitaryGroup.smul_def, hinf, hfin]

end TauCeti
