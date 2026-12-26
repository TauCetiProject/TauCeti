/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The negative of a hermitian space with an adelic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`. For a
finite adele `c` with `conj c · c = −1` (which exists in a CM field containing a primitive fourth
and a primitive seventh root of unity, `IsCMField.exists_star_mul_self_eq_neg_one`), the
**negative** `V⁻ = (−J, (x_∞, x_f c))` is a hermitian space with an adelic frame of signs `−s`:
at the infinite places `x_∞* (−J) x_∞ = −diag(s)`, and at the finite places
`(x_f c)* (−J) (x_f c) = −(conj c · c) = 1`.

## Main definitions

* `TauCeti.FramedHermitianSpace.neg`: the negative `V⁻` of `V`.

## Main results

* `TauCeti.FramedHermitianSpace.negEquiv_mem_rationalPoints_neg_iff`: `V` and `V⁻` have the same
  rational points, under the isomorphism `G(s) ≃ G(-s)` keeping the matrices.
* `TauCeti.FramedHermitianSpace.negEquivOfEq_mem_rationalPoints_castSigns_neg_iff`: the same for
  signs `s'` equal to `-s`.

## Provenance

Ported from `New.Space.neg` in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
`TauCeti.FramedHermitianSpace.negEquiv_mem_rationalPoints_neg_iff` is adapted from
`New.Exchange.neg_mem_neg_Gamma_iff` in `src/New/Determinant/Exchange/RemovingPlanes.lean` there.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- The **negative** `V⁻ = (−J, (x_∞, x_f c))` of a hermitian space `V = (J, x)` with an adelic
frame of signs `s`, for a finite adele `c` with `conj c · c = −1`: a hermitian space with an
adelic frame of signs `−s`. -/
noncomputable def neg : FramedHermitianSpace E (-s) where
  gram := -V.gram
  frame := (V.frame.1, V.frame.2 * GeneralLinearGroup.scalar ι
    (Units.mkOfMulEqOne c (-star c) (by rw [mul_neg, mul_comm, hc, neg_neg])))
  star_mul_gram_mul_fst := by
    rw [Matrix.map_neg _ (map_neg _), Matrix.mul_neg, Matrix.neg_mul, V.star_mul_gram_mul_fst,
      diagonal_neg]
    simp
  star_mul_gram_mul_snd := by
    rw [GeneralLinearGroup.coe_mul_scalar, Units.val_mkOfMulEqOne, Matrix.map_neg _ (map_neg _)]
    simp [V.star_mul_gram_mul_snd, smul_smul, mul_comm c, hc]

/-- The Gram matrix of `V⁻` is `−J`. -/
@[simp]
theorem gram_neg : (V.neg hc).gram = -V.gram :=
  (rfl)

/-- The archimedean frame of `V⁻` is that of `V`. -/
@[simp]
theorem frame_fst_neg : (V.neg hc).frame.1 = V.frame.1 :=
  (rfl)

/-- The finite frame of `V⁻` is the product of `x_f` with the scalar matrix of the unit `c`. -/
theorem frame_snd_neg :
    (V.neg hc).frame.2 = V.frame.2 * GeneralLinearGroup.scalar ι
      (Units.mkOfMulEqOne c (-star c) (by rw [mul_neg, mul_comm, hc, neg_neg])) :=
  (rfl)

/-- The matrix of the finite frame of `V⁻` is `x_f c`. -/
@[simp]
theorem val_frame_snd_neg :
    ((V.neg hc).frame.2 : Matrix ι ι 𝔸ᶠ[E]) = c • (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) :=
  GeneralLinearGroup.coe_mul_scalar _ _

/-- **`V` and `V⁻` have the same rational points**: `g⁻ ∈ G(-s)` lies in `Γ_{V⁻}` exactly when
`g ∈ Γ_V`. -/
@[simp]
theorem negEquiv_mem_rationalPoints_neg_iff (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquiv E s g ∈ (V.neg hc).rationalPoints ↔ g ∈ V.rationalPoints := by
  have hU : unitaryGroupOf (V.neg hc).gram = unitaryGroupOf V.gram := by
    rw [gram_neg, unitaryGroupOf_neg]
  -- The frames `x_f` and `x_f c` differ by a scalar, so they conjugate `γ` to the same matrix.
  have hemb (γ : unitaryGroupOf V.gram) :
      (V.neg hc).rationalEmbedding ((MulEquiv.subgroupCongr hU).symm γ) =
        adelicUnitaryGroup.negEquiv E s (V.rationalEmbedding γ) :=
    Subtype.ext <| by
      rw [coe_rationalEmbedding, frame_snd_neg,
        GeneralLinearGroup.mul_scalar_inv_mul_mul_mul_scalar]
      simp
  rw [rationalPoints_def, rationalPoints_def, MonoidHom.mem_range, MonoidHom.mem_range]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨MulEquiv.subgroupCongr hU γ, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨_, hγ ▸ hemb γ⟩⟩
  exact (adelicUnitaryGroup.negEquiv E s).injective (by rw [← hemb, MulEquiv.symm_apply_apply, hγ])

/-- `negEquiv_mem_rationalPoints_neg_iff` for signs `s'` equal to `-s`, with `V⁻` read with the
signs `s'` (`castSigns`). -/
theorem negEquivOfEq_mem_rationalPoints_castSigns_neg_iff {s' : ι → ℤˣ} (hs : s' = -s)
    (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.negEquivOfEq hs g ∈ ((V.neg hc).castSigns hs.symm).rationalPoints ↔
      g ∈ V.rationalPoints := by
  subst hs
  rw [castSigns_rfl, adelicUnitaryGroup.negEquivOfEq_rfl]
  exact V.negEquiv_mem_rationalPoints_neg_iff hc g

end FramedHermitianSpace

end TauCeti
