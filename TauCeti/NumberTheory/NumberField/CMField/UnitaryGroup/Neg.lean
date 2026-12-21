/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic

/-!
# Adelic unitary groups of opposite signs

Let `E` be a CM field and `s` a vector of signs. The adelic unitary groups `G(s)` and `G(-s)` have
the same matrices, and so have their archimedean parts `G_∞(s)` and `G_∞(-s)`. This file adds to
the isomorphism `G(s) ≃ G(-s)`, `g ↦ g⁻` (`TauCeti.adelicUnitaryGroup.negEquiv`), its archimedean
part `G_∞(s) ≃ G_∞(-s)`, `x ↦ x⁻`, and shows that both are homeomorphisms, measurable for the
Borel σ-algebras, and compatible with the embeddings of `G_∞(s)` and `G_f` in `G(s)`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.negEquiv`: the isomorphism `G_∞(s) ≃* G_∞(-s)` keeping the
  matrices.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.continuous_negEquiv`,
  `TauCeti.adelicUnitaryGroup.continuous_negEquiv`, and the same for the inverses: the
  isomorphisms are homeomorphisms.
* `TauCeti.infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv`,
  `TauCeti.adelicUnitaryGroup.measurableEmbedding_negEquiv`: they are measurable embeddings.
* `TauCeti.adelicUnitaryGroup.negEquiv_ofInfinite`, `TauCeti.adelicUnitaryGroup.negEquiv_ofFinite`:
  `(x, 1)⁻ = (x⁻, 1)` and `(1, k)⁻ = (1, k)`.

## Attribution

The isomorphisms are those of `New.G.neg` as used in `New.Exchange.isForm_neg_iff_and_integral_neg`,
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The isomorphism `G_∞(s) ≃* G_∞(-s)`, `x ↦ x⁻`, keeping the matrices. -/
def infiniteAdelicUnitaryGroup.negEquiv (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s ≃* infiniteAdelicUnitaryGroup E (-s) :=
  MulEquiv.subgroupCongr (infiniteAdelicUnitaryGroup_neg s).symm

variable {E}

/-- `x⁻` has the matrix of `x`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquiv {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E s) :
    (infiniteAdelicUnitaryGroup.negEquiv E s x : GL ι (InfiniteAdeleRing E)) = x :=
  MulEquiv.subgroupCongr_apply _ _

/-- The inverse of `x ↦ x⁻` keeps the matrices. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_negEquiv_symm {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E (-s)) :
    ((infiniteAdelicUnitaryGroup.negEquiv E s).symm x : GL ι (InfiniteAdeleRing E)) = x :=
  MulEquiv.subgroupCongr_symm_apply _ _

/-- The isomorphism `G_∞(s) ≃* G_∞(-s)` is continuous. -/
@[fun_prop]
theorem infiniteAdelicUnitaryGroup.continuous_negEquiv {s : ι → ℤˣ} :
    Continuous (infiniteAdelicUnitaryGroup.negEquiv E s) :=
  continuous_induced_rng.2 <| continuous_subtypeVal.congr fun x ↦ by simp

/-- The inverse of the isomorphism `G_∞(s) ≃* G_∞(-s)` is continuous. -/
@[fun_prop]
theorem infiniteAdelicUnitaryGroup.continuous_negEquiv_symm {s : ι → ℤˣ} :
    Continuous (infiniteAdelicUnitaryGroup.negEquiv E s).symm :=
  continuous_induced_rng.2 <| continuous_subtypeVal.congr fun x ↦ by simp

/-- The isomorphism `G(s) ≃* G(-s)` is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_negEquiv {s : ι → ℤˣ} :
    Continuous (adelicUnitaryGroup.negEquiv E s) :=
  continuous_induced_rng.2 <| continuous_subtypeVal.congr fun g ↦ by simp

/-- The inverse of the isomorphism `G(s) ≃* G(-s)` is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_negEquiv_symm {s : ι → ℤˣ} :
    Continuous (adelicUnitaryGroup.negEquiv E s).symm :=
  continuous_induced_rng.2 <| continuous_subtypeVal.congr fun g ↦ by simp

/-- `(x, 1)⁻ = (x⁻, 1)` for `x ∈ G_∞(s)`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_ofInfinite {s : ι → ℤˣ}
    (x : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquiv E s (adelicUnitaryGroup.ofInfinite E s x) =
      adelicUnitaryGroup.ofInfinite E (-s) (infiniteAdelicUnitaryGroup.negEquiv E s x) :=
  Subtype.ext (by simp)

/-- `(1, k)⁻ = (1, k)` for `k ∈ G_f`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_ofFinite {s : ι → ℤˣ} (k : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.negEquiv E s (adelicUnitaryGroup.ofFinite E s k) =
      adelicUnitaryGroup.ofFinite E (-s) k :=
  Subtype.ext (by simp)

/-- `(1, k)` in `G(s)` is the inverse image of `(1, k)` in `G(-s)`, for `k ∈ G_f`. -/
@[simp]
theorem adelicUnitaryGroup.negEquiv_symm_ofFinite {s : ι → ℤˣ}
    (k : finiteAdelicUnitaryGroup E ι) :
    (adelicUnitaryGroup.negEquiv E s).symm (adelicUnitaryGroup.ofFinite E (-s) k) =
      adelicUnitaryGroup.ofFinite E s k := by
  rw [MulEquiv.symm_apply_eq, adelicUnitaryGroup.negEquiv_ofFinite]

/-- The isomorphism `G_∞(s) ≃* G_∞(-s)` is a measurable embedding. -/
theorem infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv {s : ι → ℤˣ}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (-s))] :
    MeasurableEmbedding (infiniteAdelicUnitaryGroup.negEquiv E s) :=
  let T : infiniteAdelicUnitaryGroup E s ≃ₜ infiniteAdelicUnitaryGroup E (-s) :=
    { (infiniteAdelicUnitaryGroup.negEquiv E s).toEquiv with }
  T.measurableEmbedding

/-- The isomorphism `G(s) ≃* G(-s)` is a measurable embedding. -/
theorem adelicUnitaryGroup.measurableEmbedding_negEquiv {s : ι → ℤˣ}
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (adelicUnitaryGroup E (-s))] [BorelSpace (adelicUnitaryGroup E (-s))] :
    MeasurableEmbedding (adelicUnitaryGroup.negEquiv E s) :=
  let T : adelicUnitaryGroup E s ≃ₜ adelicUnitaryGroup E (-s) :=
    { (adelicUnitaryGroup.negEquiv E s).toEquiv with }
  T.measurableEmbedding

end TauCeti
