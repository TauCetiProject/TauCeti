/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IsotropicFrame.Shear
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

/-!
# Isotropic shears of the finite adelic unitary group of a CM field

Let `E` be a CM field and `S` a set of finite places. An isotropic shear `1 + z x x*`
(`TauCeti.isotropicShear`) of the finite adelic unitary group `G_f(m)`, by a skew finite adele `z`
that vanishes outside `S`, is `1` at every place outside `S`
(`TauCeti.finiteAdelicUnitaryGroup.isotropicShear_mem_supportedOn`). With an integral isotropic
frame (`NumberField.IsCMField.exists_integral_isotropic_frame`) and a skew adele large at the places
of `A ∪ conj A` (`NumberField.IsCMField.exists_star_eq_neg_and_one_lt_valued`), this gives shears
supported on `A ∪ conj A` that are far from integral there.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isotropicShear_mem_supportedOn`: an isotropic shear by a skew
  adele supported on `S` is supported on `S`.

## Attribution

Adapted from `New.SiegelWeil.isotropicShear_mem_supportedOn` in
`src/Lib/SiegelWeil/RallisInner/DualDatum.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {m n : Type*} [Fintype m]
  [DecidableEq m] [Fintype n]

/-- An isotropic shear `1 + z x x*` by a skew finite adele `z` that vanishes outside `S` is
supported on `S`: it is `1` at every place outside `S`. -/
theorem isotropicShear_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))} {z : 𝔸ᶠ[E]}
    (hz : star z = -z) (hz_supp : ∀ w ∉ S, z w = 0) {x : Matrix m n 𝔸ᶠ[E]} (hx : xᴴ * x = 0) :
    (isotropicShear hz hx : finiteAdelicUnitaryGroup E m) ∈ supportedOn E m S := by
  refine mem_supportedOn_iff.2 fun w hw ↦ GeneralLinearGroup.ext fun i j ↦ ?_
  rw [proj_apply, coe_isotropicShear]
  simp [Matrix.one_apply, hz_supp w hw, apply_ite (fun y : 𝔸ᶠ[E] ↦ y w)]

end TauCeti.finiteAdelicUnitaryGroup
