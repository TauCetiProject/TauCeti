/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Doubling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# The doubled space

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`, and
`V⁻ = (−J, (x_∞, x_f c))` its negative for a finite adele `c` with `conj c · c = −1`
(`TauCeti.FramedHermitianSpace.neg`). The doubled space `V ⊕ V⁻` has Gram matrix `diag(J, −J)`,
which is split over the empty core by the diagonal `k = (1; 1)` and the antidiagonal
`l = ½ (J⁻¹; −J⁻¹)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.doublingSplitting`: the diagonal splitting of `V ⊕ V⁻` over the
  standard space on the empty index type.

## Provenance

Ported from `New.Space.diagonalSplitting` in the files
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` and
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- The **diagonal splitting** of the doubled space `V ⊕ V⁻` over the standard space on the empty
index type, with isotropic frames the diagonal `k = (1; 1)` and the antidiagonal
`l = ½ (J⁻¹; −J⁻¹)`. -/
noncomputable def doublingSplitting :
    IsotropicSplitting (V.sum (V.neg hc)).gram (standard E Empty).gram ι :=
  (IsotropicSplitting.doubling V.isHermitian_gram V.isUnit_gram _).copy
    (A' := (V.sum (V.neg hc)).gram) (A₀' := (standard E Empty).gram) (by rw [gram_sum, gram_neg])
    rfl

/-- The frame `k` of the diagonal splitting of `V ⊕ V⁻` is the diagonal `(1; 1)`. -/
@[simp]
theorem doublingSplitting_k : (V.doublingSplitting hc).k = fromRows 1 1 := by
  simp [doublingSplitting]

/-- The core embedding of the diagonal splitting of `V ⊕ V⁻` is zero, the core being empty. -/
@[simp]
theorem doublingSplitting_ι : (V.doublingSplitting hc).ι = 0 :=
  Subsingleton.elim _ _

/-- The frame `l` of the diagonal splitting of `V ⊕ V⁻` is the antidiagonal `½ (J⁻¹; −J⁻¹)`. -/
@[simp]
theorem doublingSplitting_l :
    (V.doublingSplitting hc).l = fromRows ((⅟2 : E) • V.gram⁻¹) (-((⅟2 : E) • V.gram⁻¹)) := by
  simp [doublingSplitting]

end FramedHermitianSpace

end TauCeti
