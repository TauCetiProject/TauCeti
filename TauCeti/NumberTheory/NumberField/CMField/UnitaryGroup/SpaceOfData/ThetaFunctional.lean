/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# Theta functionals on the space of data

Let `V = (J, x)` be a hermitian space with an adelic frame of signs `s` over a CM field `E`
(`TauCeti.FramedHermitianSpace`), with rational vectors `Λ_V = x⁻¹ E^ι` in `𝔸^ι = E_∞^ι × 𝔸_f^ι`
(`TauCeti.FramedHermitianSpace.rationalVectors`). On the space of data `𝒮(V)`
(`TauCeti.WeilData.spaceOfData`) the Heisenberg datum is the adelic datum
`β_s(x, y) = ψ(½ j · y* ε_s x)` of `t = j/2`, and `Λ_V` is a self-dual lattice of it.

So the abstract theory of theta functionals of `TauCeti.Analysis.HeisenbergModel.ThetaFunctional`
applies to `Λ_V` on `𝒮(V)`: after rewriting with `TauCeti.WeilData.dataHeisenbergRep_eq` and
`TauCeti.WeilData.dataVacuum_eq`, theta functionals exist
(`TauCeti.ReproducingModel.exists_isThetaFunctional`) and every invariant bounded form is a
multiple of one (`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`), the summation formula holds
(`TauCeti.ReproducingModel.IsLatticeInvariant.hasSum_mul_innerSL`,
`TauCeti.ReproducingModel.IsThetaFunctional.hasSum_innerSL`), the inner product is the mean of the
theta functions (`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`), and a vector is
determined by its theta function
(`TauCeti.ReproducingModel.IsThetaFunctional.injective_apply_heisenbergRep`), each with
`TauCeti.WeilData.isSelfDualLattice_rationalVectors` supplying the self-duality.

## Main results

* `TauCeti.WeilData.isSelfDualLattice_rationalVectors`: `Λ_V` is a self-dual lattice of the
  Heisenberg datum of the space of data.
-/

public section

open NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational vectors `Λ_V` are a self-dual lattice of the Heisenberg datum
`β_s(x, y) = ψ(½ j · y* ε_s x)` of the space of data. -/
theorem isSelfDualLattice_rationalVectors :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).IsSelfDualLattice
      V.rationalVectors :=
  V.isSelfDualLattice_rationalVectors _ _ (div_ne_zero W.j_ne_zero two_ne_zero)

end TauCeti.WeilData
